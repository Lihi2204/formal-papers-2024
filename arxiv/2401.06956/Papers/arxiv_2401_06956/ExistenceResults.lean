module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqiang Wei, Yingyi Wu, Bin Xu, "A note on
   Rational Maps with three branching points on the Riemann sphere", arXiv:2401.06956,
   https://arxiv.org/abs/2401.06956. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Multiset.Fold
public import Papers.arxiv_2401_06956.Defs

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2401_06956.BelyiSphereBridge
import Papers.arxiv_2401_06956.PowerFactorization
import Papers.arxiv_2401_06956.WeightedTreeBoccara

/-!
# Existence Results and Concrete Realizability Classifications

Formalizes Section 3 of `arXiv:2401.06956` (`main.tex`,
lines 359–446): necessary and sufficient conditions for sphere realizability of three-branch-point
branching data in degrees $2k$, $9$, and $15$, together with concrete non-vacuity witnesses for
realizable and exceptional sphere branching data.

## Main declarations

- `Papers.«arxiv-2401.06956».isRealizableOnSphere_two_k_pair_iff`: Theorem 3.1 (`Main-th2`),
  degree-$2k$ classification for $\{[\alpha_1, \alpha_2], [2, \ldots, 2], [2, \ldots, 2]\}$.
- `Papers.«arxiv-2401.06956».isRealizableOnSphere_two_k_general_iff`: Theorem 3.3, general
  degree-$2k$ classification for $\{[\alpha_1, \ldots, \alpha_{x+1}], [2, \ldots, 2],
  [2, \ldots, 2, 2x]\}$.
- `Papers.«arxiv-2401.06956».isRealizableOnSphere_two_k_triple_iff`: Theorem 3.2 (`Main-th3`),
  degree-$2k$ classification for $\{[\alpha_1, \alpha_2, \alpha_3], [2, \ldots, 2],
  [2, \ldots, 2, 4]\}$.
- `Papers.«arxiv-2401.06956».example_deg_nine_iff`: Example 3.1, degree-$9$ classification.
- `Papers.«arxiv-2401.06956».example_deg_fifteen_iff`: Example 3.2, degree-$15$ classification.
- `Papers.«arxiv-2401.06956».isRealizableOnSphere_deg_four_witness`,
  `Papers.«arxiv-2401.06956».isRealizableOnSphere_deg_six_witness`,
  `Papers.«arxiv-2401.06956».isRealizableOnSphere_deg_fifteen_witness`,
  `Papers.«arxiv-2401.06956».isExceptionalOnSphere_deg_four_witness`,
  `Papers.«arxiv-2401.06956».isExceptionalOnSphere_deg_nine_witness`,
  `Papers.«arxiv-2401.06956».isExceptionalOnSphere_deg_fifteen_witness`: concrete non-vacuity
  witnesses on the Riemann sphere.

## Source correspondence

Corresponds to Section 3 of `arXiv:2401.06956v9` (`main.tex`,
lines 359–446).
-/

@[expose] public section

namespace Papers.arxiv_2401_06956

open Equiv Function Multiset OnePoint Set TauCeti.RiemannSurface

/-! ### Multiset GCD, Parity, and Partition Helpers -/

private lemma dvd_fold_gcd_iff {d : ℕ} {s : Multiset ℕ} :
    d ∣ s.fold Nat.gcd 0 ↔ ∀ a ∈ s, d ∣ a := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.fold_cons_left, Nat.dvd_gcd_iff]
    exact ⟨fun ⟨h1, h2⟩ a ha ↦ (Multiset.mem_cons.mp ha).elim (fun h ↦ h ▸ h1) (ih.mp h2 a),
      fun h ↦ ⟨h x (Multiset.mem_cons_self _ _),
        ih.mpr fun a ha ↦ h a (Multiset.mem_cons_of_mem ha)⟩⟩

private lemma fold_gcd_dvd_of_mem {s : Multiset ℕ} {a : ℕ} (ha : a ∈ s) :
    s.fold Nat.gcd 0 ∣ a :=
  dvd_fold_gcd_iff.mp dvd_rfl a ha

private lemma dvd_sum_of_forall_dvd {d : ℕ} {s : Multiset ℕ} (h : ∀ a ∈ s, d ∣ a) :
    d ∣ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.sum_cons]
    exact Nat.dvd_add (h x (Multiset.mem_cons_self x t))
      (ih fun a ha ↦ h a (Multiset.mem_cons_of_mem ha))

private lemma fold_gcd_pos_of_pos {s : Multiset ℕ} (hne : s ≠ 0) (hpos : ∀ a ∈ s, 0 < a) :
    0 < s.fold Nat.gcd 0 := by
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  exact Nat.pos_of_dvd_of_pos (fold_gcd_dvd_of_mem ha) (hpos a ha)

private lemma map_mul_div_eq_self {s : Multiset ℕ} {d : ℕ} (hd : ∀ a ∈ s, d ∣ a) :
    (s.map (· / d)).map (d * ·) = s := by
  rw [Multiset.map_map]; conv_rhs => rw [← Multiset.map_id' s]
  exact Multiset.map_congr rfl fun a ha ↦ Nat.mul_div_cancel' (hd a ha)

private lemma sum_le_card_of_le_one {s : Multiset ℕ} (h : ∀ a ∈ s, a ≤ 1) : s.sum ≤ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    have hx := h x (Multiset.mem_cons_self x t)
    have ht := ih fun a ha ↦ h a (Multiset.mem_cons_of_mem ha)
    rw [Multiset.sum_cons, Multiset.card_cons]; omega

private lemma exists_one_lt_of_card_lt_sum {s : Multiset ℕ} (h : s.card < s.sum) :
    ∃ a ∈ s, 1 < a := by
  by_contra hall; push Not at hall; have := sum_le_card_of_le_one hall; omega

private lemma even_sum_of_forall_even {s : Multiset ℕ} (h : ∀ a ∈ s, Even a) : Even s.sum := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, rfl⟩
  | cons x t ih =>
    rw [Multiset.sum_cons]
    exact (h x (Multiset.mem_cons_self x t)).add
      (ih fun a ha ↦ h a (Multiset.mem_cons_of_mem ha))

private lemma exists_odd_mem_of_odd_sum {s : Multiset ℕ} (h : Odd s.sum) :
    ∃ a ∈ s, Odd a := by
  by_contra hall; push Not at hall
  exact (Nat.not_even_iff_odd.mpr h) (even_sum_of_forall_even hall)

private lemma card_filter_odd_ge_of_canSplitInto {r k : ℕ} {μ : Multiset ℕ}
    (h : CanSplitInto r k μ) (hk : Odd k) :
    r ≤ (μ.filter Odd).card := by
  classical
  obtain ⟨ν, hν, rfl⟩ := h
  have h1 : ∀ i : Fin r, 1 ≤ ((ν i).filter Odd).card := fun i ↦ by
    obtain ⟨a, ha, hodd⟩ := exists_odd_mem_of_odd_sum ((hν i).1.symm ▸ hk)
    exact Multiset.card_pos_iff_exists_mem.mpr ⟨a, Multiset.mem_filter.mpr ⟨ha, hodd⟩⟩
  have hfilter_sum : ∀ (s : Finset (Fin r)),
      ((∑ i ∈ s, ν i).filter Odd).card = ∑ i ∈ s, ((ν i).filter Odd).card := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, Multiset.filter_add, Multiset.card_add, ih]
  calc r = ∑ _ : Fin r, 1 := by simp
    _ ≤ ∑ i : Fin r, ((ν i).filter Odd).card := Finset.sum_le_sum fun i _ ↦ h1 i
    _ = ((∑ i : Fin r, ν i).filter Odd).card := (hfilter_sum Finset.univ).symm

/-! ### Belyi, Squaring, and Cubing Constructions on the Riemann Sphere -/

private lemma exists_belyi_of_gcd_le {k x : ℕ} {a b : Multiset ℕ}
    (hk : 1 ≤ k) (hx : 1 ≤ x)
    (ha_sum : a.sum = k) (ha_pos : ∀ p ∈ a, 0 < p)
    (hb_sum : b.sum = k) (hb_pos : ∀ p ∈ b, 0 < p)
    (hcard : a.card + b.card = x + 1)
    (hgcd : x ≤ k / (a + b).fold Nat.gcd 0) :
    ∃ g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ),
      degree g = k ∧
      g.branchValues ⊆ {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), (∞ : OnePoint ℂ)} ∧
      fiberPartition g ((0 : ℂ) : OnePoint ℂ) = a ∧
      fiberPartition g ((1 : ℂ) : OnePoint ℂ) = b ∧
      fiberPartition g (∞ : OnePoint ℂ) = x ::ₘ Multiset.replicate (k - x) 1 := by
  obtain ⟨T, hconn, h0, h1, hinf, htriv⟩ :=
    exists_connected_permutationTriple_with_trivialOrbifoldCoverings hk hx ha_sum ha_pos hb_sum
      hb_pos hcard hgcd
  obtain ⟨g, hdeg, hbv, hf0, hf1, hfinf⟩ :=
    exists_rationalMap_of_hasTrivialOrbifoldCoverings T hconn htriv
  exact ⟨g, hdeg, hbv, hf0.trans h0, hf1.trans h1, hfinf.trans hinf⟩

private lemma square_realizable_of_three_points
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {k : ℕ} (hdeg : degree g = k)
    {y₁ y₂ y₃ : OnePoint ℂ} (hy₁₂ : y₁ ≠ y₂) (hy₁₃ : y₁ ≠ y₃) (hy₂₃ : y₂ ≠ y₃)
    (hbv : g.branchValues ⊆ {y₁, y₂, y₃})
    {a b c : Multiset ℕ}
    (hf₁ : fiberPartition g y₁ = a) (hf₂ : fiberPartition g y₂ = b)
    (hf₃ : fiberPartition g y₃ = c) (hgt : ∃ p ∈ a + b, 1 < p) :
    IsRealizableOnSphere (2 * k) {a + b, Multiset.replicate k 2, c.map (2 * ·)} := by
  classical
  obtain ⟨φ, hφ₁, hφ₂, hφ₃⟩ := exists_mobiusHom_map_three hy₁₂ hy₁₃ hy₂₃
    (fun h ↦ (by norm_num : (-1 : ℂ) ≠ 1) (OnePoint.coe_injective h))
    (fun h ↦ (by norm_num : (-1 : ℂ) ≠ 0) (OnePoint.coe_injective h))
    (fun h ↦ one_ne_zero (OnePoint.coe_injective h))
  let h := (mobiusHom φ).comp g
  have hh_deg : degree h = k := (degree_mobiusHom_comp φ g).trans hdeg
  have hh_bv : h.branchValues ⊆
      {((-1 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ)} := by
    rw [branchValues_mobiusHom_comp]; rintro y ⟨x, hx, rfl⟩
    rcases hbv hx with rfl | rfl | rfl
    · exact Or.inl hφ₁
    · exact Or.inr (Or.inl hφ₂)
    · exact Or.inr (Or.inr hφ₃)
  have h20 : (2 : ℕ) ≠ 0 := by norm_num
  let f := (FiniteHolomorphicMap.spherePow h20).comp h
  have hf_deg : degree f = 2 * k := by
    rw [TauCeti.RiemannSurface.degree_comp, FiniteHolomorphicMap.coe_spherePow,
      degree_onePointMap_pow, hh_deg]
  have hf_part1 : fiberPartition f ((1 : ℂ) : OnePoint ℂ) = a + b := by
    have hS : ∀ ζ : ℂ, ζ ∈ ({(-1 : ℂ), (1 : ℂ)} : Finset ℂ) ↔ ζ ^ 2 = 1 := fun ζ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, sq_eq_one_iff]; tauto
    rw [fiberPartition_spherePow_comp_coe h h20 one_ne_zero hS,
      Finset.sum_pair (by norm_num : (-1 : ℂ) ≠ 1), ← hφ₁, ← hφ₂,
      fiberPartition_mobiusHom_comp, fiberPartition_mobiusHom_comp, hf₁, hf₂]
  have hf_part0 : fiberPartition f ((0 : ℂ) : OnePoint ℂ) = c.map (2 * ·) := by
    rw [fiberPartition_spherePow_comp_zero h h20, ← hφ₃, fiberPartition_mobiusHom_comp, hf₃]
  have hinf_notMem : (∞ : OnePoint ℂ) ∉ h.branchValues := fun hmem ↦ by
    rcases hh_bv hmem with h | h | h <;> exact OnePoint.coe_ne_infty _ h.symm
  have hf_partinf : fiberPartition f ∞ = Multiset.replicate k 2 := by
    rw [fiberPartition_spherePow_comp_infty h h20,
      fiberPartition_eq_replicate_one_of_notMem_branchValues h hinf_notMem, hh_deg,
      Multiset.map_replicate, mul_one]
  have hf_bv : f.branchValues = {((1 : ℂ) : OnePoint ℂ), ∞, ((0 : ℂ) : OnePoint ℂ)} := by
    apply Set.Subset.antisymm
    · rw [branchValues_spherePow_comp_eq h (by norm_num : 2 ≤ 2)]
      rintro y (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · rcases hh_bv hx with rfl | rfl | rfl
        · exact Or.inl (by simp [FiniteHolomorphicMap.coe_spherePow])
        · exact Or.inl (by simp [FiniteHolomorphicMap.coe_spherePow])
        · exact Or.inr (Or.inr (by simp [FiniteHolomorphicMap.coe_spherePow]))
    · rintro y (rfl | rfl | rfl)
      · exact (mem_branchValues_iff_exists_one_lt_fiberPartition f _).mpr (hf_part1.symm ▸ hgt)
      · rw [branchValues_spherePow_comp_eq h (by norm_num : 2 ≤ 2)]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [branchValues_spherePow_comp_eq h (by norm_num : 2 ≤ 2)]; exact Set.mem_insert _ _
  have hf_bv_fin : f.finite_branchValues.toFinset =
      {((1 : ℂ) : OnePoint ℂ), ∞, ((0 : ℂ) : OnePoint ℂ)} := by ext y; simp [hf_bv]
  have h10 : ((1 : ℂ) : OnePoint ℂ) ≠ ((0 : ℂ) : OnePoint ℂ) :=
    fun h ↦ one_ne_zero (OnePoint.coe_injective h)
  refine ⟨f, hf_deg, ?_⟩
  rw [branchingDatum_def, hf_bv_fin,
    Finset.insert_val_of_notMem (by simp [h10, OnePoint.coe_ne_infty]),
    Finset.insert_val_of_notMem (by simp [(OnePoint.coe_ne_infty (0 : ℂ)).symm]),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
    hf_part1, hf_partinf, hf_part0]; rfl

private lemma cube_belyi_realizable
    (g : FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)) {k : ℕ} (hdeg : degree g = k)
    (hbv : g.branchValues ⊆ {((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞})
    {a b c : Multiset ℕ}
    (hf0 : fiberPartition g ((0 : ℂ) : OnePoint ℂ) = a)
    (hf1 : fiberPartition g ((1 : ℂ) : OnePoint ℂ) = b)
    (hfinf : fiberPartition g ∞ = c) (hgt : ∃ p ∈ a + b + c, 1 < p) :
    IsRealizableOnSphere (3 * k)
      {a + b + c, Multiset.replicate k 3, Multiset.replicate k 3} := by
  classical
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hω3 : ω ^ 3 = 1 := by
    rw [show ω ^ 3 = Complex.exp ((3 : ℕ) * (2 * Real.pi * Complex.I / 3)) from
      (Complex.exp_nat_mul _ 3).symm,
      show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
        push_cast; ring, Complex.exp_two_pi_mul_I]
  have hω_ne1 : ω ≠ 1 := by
    intro h1
    rw [show (1 : ℂ) = Complex.exp 0 from Complex.exp_zero.symm,
      Complex.exp_eq_exp_iff_exists_int] at h1
    obtain ⟨n, hn⟩ := h1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have h3z : (1 : ℤ) = 3 * n := Int.cast_injective (α := ℂ) <| by
      simpa using (show (1 : ℂ) = (3 * n : ℤ) by
        push_cast; apply mul_left_cancel₀ hpi; linear_combination 3 * hn)
    omega
  have hω_ne0 : ω ≠ 0 := fun h ↦ by simp [h] at hω3
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω_ne0
  have hω_sum : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hω3 : (ω - 1) * (ω ^ 2 + ω + 1) = 0)).resolve_left
      (sub_ne_zero.mpr hω_ne1)
  have hω2_ne1 : ω ^ 2 ≠ 1 := fun h ↦ hω_ne1 (by linear_combination hω3 - ω * h)
  have hω_ne_ω2 : ω ≠ ω ^ 2 := fun h ↦
    hω_ne1 (mul_left_cancel₀ hω_ne0 (by linear_combination -h : ω * ω = ω * 1))
  have h01 : ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) :=
    fun h ↦ zero_ne_one (OnePoint.coe_injective h)
  obtain ⟨φ, hφ0, hφ1, hφinf⟩ := exists_mobiusHom_map_three h01
    (OnePoint.coe_ne_infty 0) (OnePoint.coe_ne_infty 1)
    (fun h ↦ hω_ne1 (OnePoint.coe_injective h).symm)
    (fun h ↦ hω2_ne1 (OnePoint.coe_injective h).symm)
    (fun h ↦ hω_ne_ω2 (OnePoint.coe_injective h))
  let h := (mobiusHom φ).comp g
  have h30 : (3 : ℕ) ≠ 0 := by norm_num
  let f := (FiniteHolomorphicMap.spherePow h30).comp h
  have hf_deg : degree f = 3 * k := by
    rw [TauCeti.RiemannSurface.degree_comp, FiniteHolomorphicMap.coe_spherePow,
      degree_onePointMap_pow, degree_mobiusHom_comp, hdeg]
  have hh_bv : h.branchValues ⊆
      {((1 : ℂ) : OnePoint ℂ), (ω : OnePoint ℂ), ((ω ^ 2 : ℂ) : OnePoint ℂ)} := by
    rw [branchValues_mobiusHom_comp]; rintro y ⟨x, hx, rfl⟩
    rcases hbv hx with rfl | rfl | rfl
    · exact Or.inl hφ0
    · exact Or.inr (Or.inl hφ1)
    · exact Or.inr (Or.inr hφinf)
  have h0_notMem : ((0 : ℂ) : OnePoint ℂ) ∉ h.branchValues := fun hmem ↦ by
    rcases hh_bv hmem with h1 | h2 | h3
    · exact zero_ne_one (OnePoint.coe_injective h1)
    · exact hω_ne0 (OnePoint.coe_injective h2).symm
    · exact hω2_ne0 (OnePoint.coe_injective h3).symm
  have hinf_notMem : (∞ : OnePoint ℂ) ∉ h.branchValues := fun hmem ↦ by
    rcases hh_bv hmem with h | h | h <;> exact OnePoint.coe_ne_infty _ h.symm
  have hf_part0 : fiberPartition f ((0 : ℂ) : OnePoint ℂ) = Multiset.replicate k 3 := by
    rw [fiberPartition_spherePow_comp_zero h h30,
      fiberPartition_eq_replicate_one_of_notMem_branchValues h h0_notMem,
      degree_mobiusHom_comp, hdeg, Multiset.map_replicate, mul_one]
  have hf_partinf : fiberPartition f ∞ = Multiset.replicate k 3 := by
    rw [fiberPartition_spherePow_comp_infty h h30,
      fiberPartition_eq_replicate_one_of_notMem_branchValues h hinf_notMem,
      degree_mobiusHom_comp, hdeg, Multiset.map_replicate, mul_one]
  have hf_part1 : fiberPartition f ((1 : ℂ) : OnePoint ℂ) = a + b + c := by
    have hS : ∀ ζ : ℂ, ζ ∈ ({(1 : ℂ), ω, ω ^ 2} : Finset ℂ) ↔ ζ ^ 3 = 1 := fun ζ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl)
        · norm_num
        · exact hω3
        · linear_combination (ω ^ 3 + 1) * hω3
      · intro hζ
        have hfac : (ζ - 1) * ((ζ - ω) * (ζ - ω ^ 2)) = 0 := by
          linear_combination hζ - (ζ ^ 2 - ζ) * hω_sum - (1 - ζ) * hω3
        rcases mul_eq_zero.mp hfac with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · rcases mul_eq_zero.mp h2 with h2a | h2b
          · exact Or.inr (Or.inl (sub_eq_zero.mp h2a))
          · exact Or.inr (Or.inr (sub_eq_zero.mp h2b))
    rw [fiberPartition_spherePow_comp_coe h h30 one_ne_zero hS,
      Finset.sum_insert (by simp [hω_ne1.symm, hω2_ne1.symm]), Finset.sum_pair hω_ne_ω2,
      ← hφ0, ← hφ1, ← hφinf, fiberPartition_mobiusHom_comp, fiberPartition_mobiusHom_comp,
      fiberPartition_mobiusHom_comp, hf0, hf1, hfinf, add_assoc]
  have hf_bv : f.branchValues = {((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞} := by
    apply Set.Subset.antisymm
    · rw [branchValues_spherePow_comp_eq h (by norm_num : 2 ≤ 3)]
      rintro y (rfl | rfl | ⟨x, hx, rfl⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · rcases hh_bv hx with rfl | rfl | rfl
        · exact Or.inl (by simp [FiniteHolomorphicMap.coe_spherePow])
        · exact Or.inl (by simp [FiniteHolomorphicMap.coe_spherePow, hω3])
        · exact Or.inl (by
            simp only [FiniteHolomorphicMap.coe_spherePow, OnePoint.map_some]
            exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ))
              (by linear_combination (ω ^ 3 + 1) * hω3 : (ω ^ 2) ^ 3 = 1))
    · rintro y (rfl | rfl | rfl)
      · exact (mem_branchValues_iff_exists_one_lt_fiberPartition f _).mpr (hf_part1.symm ▸ hgt)
      · rw [branchValues_spherePow_comp_eq h (by norm_num : 2 ≤ 3)]; exact Set.mem_insert _ _
      · rw [branchValues_spherePow_comp_eq h (by norm_num : 2 ≤ 3)]
        exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  have hf_bv_fin : f.finite_branchValues.toFinset =
      {((1 : ℂ) : OnePoint ℂ), ((0 : ℂ) : OnePoint ℂ), ∞} := by ext y; simp [hf_bv]
  refine ⟨f, hf_deg, ?_⟩
  rw [branchingDatum_def, hf_bv_fin,
    Finset.insert_val_of_notMem (by simp [h01.symm, OnePoint.coe_ne_infty]),
    Finset.insert_val_of_notMem (by simp [OnePoint.coe_ne_infty]),
    Finset.singleton_val, Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton,
    hf_part1, hf_part0, hf_partinf]; rfl

/-! ### Theorem 3.1 (`Main-th2`) -/

/-- For $k \ge 2$ and $\alpha_1 + \alpha_2 = 2k$, the degree-$2k$ branching datum
$\{[\alpha_1, \alpha_2], [2, \ldots, 2], [2, \ldots, 2]\}$ is realized by a rational map on the
Riemann sphere if and only if $\alpha_1 = k$ and $\alpha_2 = k$
(Edmonds–Kulkarni–Stong 1984, Cui–Hu 2022). -/
theorem isRealizableOnSphere_two_k_pair_iff {k α₁ α₂ : ℕ} (hk : 2 ≤ k)
    (hsum : α₁ + α₂ = 2 * k) :
    IsRealizableOnSphere (2 * k)
      {{α₁, α₂}, Multiset.replicate k 2, Multiset.replicate k 2} ↔
      α₁ = k ∧ α₂ = k := by
  constructor
  · rintro ⟨f, hdeg, hD⟩
    have hrep : Multiset.replicate k 2 = (Multiset.replicate k 1).map (2 * ·) := by
      simp [Multiset.map_replicate]
    rw [hrep] at hD
    have hpair : ({α₁, α₂} : Multiset ℕ) = {k, k} :=
      (eq_two_and_pair_of_card_two f (r := 2) (k := k) (by omega) hk hdeg hD (by simp)).2
    have hmem : α₁ ∈ ({k, k} : Multiset ℕ) := hpair ▸ Multiset.mem_cons_self α₁ {α₂}
    have h1 : α₁ = k := by simpa using hmem
    exact ⟨h1, by omega⟩
  · rintro ⟨hα₁, hα₂⟩
    rw [hα₁, hα₂]
    have hk0 : k ≠ 0 := by omega
    let g₀ := FiniteHolomorphicMap.spherePow hk0
    have hdeg0 : degree g₀ = k := by
      rw [FiniteHolomorphicMap.coe_spherePow, degree_onePointMap_pow]
    have hbv0 : g₀.branchValues ⊆ {((0 : ℂ) : OnePoint ℂ), ∞} :=
      FiniteHolomorphicMap.branchValues_spherePow_subset hk0
    have hf0 : fiberPartition g₀ ((0 : ℂ) : OnePoint ℂ) = {k} := by
      have hfib : (g₀.finite_fiber ((0 : ℂ) : OnePoint ℂ)).toFinset = {((0 : ℂ) : OnePoint ℂ)} := by
        ext x; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_singleton, g₀, FiniteHolomorphicMap.coe_spherePow]
        cases x with | infty => simp | coe z => simp [pow_eq_zero_iff hk0]
      rw [fiberPartition_def, hfib, Finset.singleton_val, Multiset.map_singleton,
        FiniteHolomorphicMap.coe_spherePow, localMultiplicity_onePointMap_pow_zero]
    have hfinf : fiberPartition g₀ ∞ = {k} := by
      have hfib : (g₀.finite_fiber ∞).toFinset = {∞} := by
        ext x; simp only [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_singleton, g₀, FiniteHolomorphicMap.coe_spherePow]
        cases x <;> simp
      rw [fiberPartition_def, hfib, Finset.singleton_val, Multiset.map_singleton,
        FiniteHolomorphicMap.coe_spherePow, localMultiplicity_onePointMap_pow_infty]
    have hf1 : fiberPartition g₀ ((1 : ℂ) : OnePoint ℂ) = Multiset.replicate k 1 := by
      have h1not : ((1 : ℂ) : OnePoint ℂ) ∉ g₀.branchValues := fun hmem ↦ by
        rcases hbv0 hmem with h0 | hi
        · exact one_ne_zero (OnePoint.coe_injective h0)
        · exact OnePoint.coe_ne_infty (1 : ℂ) hi
      rw [fiberPartition_eq_replicate_one_of_notMem_branchValues g₀ h1not, hdeg0]
    have hreal := square_realizable_of_three_points g₀ hdeg0
      (OnePoint.coe_ne_infty (0 : ℂ)) (fun h ↦ zero_ne_one (OnePoint.coe_injective h))
      (OnePoint.coe_ne_infty (1 : ℂ)).symm
      (hbv0.trans fun y hy ↦ by rcases hy with rfl | rfl <;> simp)
      hf0 hfinf hf1 ⟨k, by simp, by omega⟩
    simpa [Multiset.map_replicate, Multiset.singleton_add] using hreal

/-! ### Theorem 3.3 (General Degree-$2k$ Classification) and Theorem 3.2 (`Main-th3`) -/

/-- For $k \ge 3$, $1 \le x \le k$, and a partition $\alpha$ of $2k$ into $x + 1$ positive parts,
the degree-$2k$ branching datum $\{\alpha, [2, \ldots, 2], [2, \ldots, 2, 2x]\}$ is realized by a
rational map on the Riemann sphere if and only if $\alpha$ can be split into two partitions of $k$
and $x \le k / \gcd(\alpha)$. -/
theorem isRealizableOnSphere_two_k_general_iff {k x : ℕ} (hk : 3 ≤ k)
    (hx : 1 ≤ x) (hxk : x ≤ k) {α : Multiset ℕ}
    (hcard : α.card = x + 1) (hsum : α.sum = 2 * k) (hpos : ∀ a ∈ α, 0 < a) :
    IsRealizableOnSphere (2 * k)
      {α, Multiset.replicate k 2, (2 * x) ::ₘ Multiset.replicate (k - x) 2} ↔
      CanSplitInto 2 k α ∧ x ≤ k / α.fold Nat.gcd 0 := by
  classical
  constructor
  · rintro ⟨f, hdeg, hD⟩
    rw [show Multiset.replicate k 2 = (Multiset.replicate k 1).map (2 * ·) by
        simp [Multiset.map_replicate],
      show (2 * x) ::ₘ Multiset.replicate (k - x) 2 =
        (x ::ₘ Multiset.replicate (k - x) 1).map (2 * ·) by simp [Multiset.map_replicate]] at hD
    obtain ⟨_, _, g, ν, hg_deg, _, hν_props, hν_sum, hDg⟩ :=
      exists_pow_factorization_of_three_branchValues f (r := 2) (k := k) (by omega) hdeg hD
    refine ⟨⟨ν, hν_props, hν_sum⟩, ?_⟩
    set d₀ := α.fold Nat.gcd 0
    have hd₀_pos : 0 < d₀ := fold_gcd_pos_of_pos (Multiset.card_pos.mp (by omega)) hpos
    have hsum2 : ν 0 + ν 1 = α := by simpa [Fin.sum_univ_two] using hν_sum
    have hd₀_ν0 : ∀ a ∈ ν 0, d₀ ∣ a := fun a ha ↦
      fold_gcd_dvd_of_mem (hsum2 ▸ Multiset.mem_add.mpr (Or.inl ha))
    have hd₀_ν1 : ∀ a ∈ ν 1, d₀ ∣ a := fun a ha ↦
      fold_gcd_dvd_of_mem (hsum2 ▸ Multiset.mem_add.mpr (Or.inr ha))
    have hd₀_dvd_k : d₀ ∣ k := (hν_props 0).1 ▸ dvd_sum_of_forall_dvd hd₀_ν0
    have hd₀_le_k : d₀ ≤ k := Nat.le_of_dvd (by omega) hd₀_dvd_k
    by_cases hd1 : d₀ = 1
    · rw [hd1, Nat.div_one]; exact hxk
    · by_cases hx1 : x = 1
      · rw [hx1]; exact Nat.div_pos hd₀_le_k hd₀_pos
      · have hd2 : 2 ≤ d₀ := by omega
        have hP_rep : ¬ ∃ a ∈ Multiset.replicate k 1, 1 < a := by
          rintro ⟨a, ha, h1⟩; simp [Multiset.mem_replicate] at ha; omega
        have hP_x : ∃ a ∈ x ::ₘ Multiset.replicate (k - x) 1, 1 < a :=
          ⟨x, Multiset.mem_cons_self _ _, by omega⟩
        have hP_ν : ∀ i : Fin 2, ∃ a ∈ ν i, 1 < a := fun i ↦ by
          have hne : ν i ≠ 0 := fun h0 ↦ by
            have := (hν_props i).1; rw [h0, Multiset.sum_zero] at this; omega
          obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
          have hdvd : d₀ ∣ a := match i with | 0 => hd₀_ν0 a ha | 1 => hd₀_ν1 a ha
          exact ⟨a, ha, lt_of_lt_of_le (by omega) (Nat.le_of_dvd ((hν_props i).2 a ha) hdvd)⟩
        have hmap_fin2 : Finset.univ.val.map ν = ({ν 0, ν 1} : Multiset (Multiset ℕ)) := by
          have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
          rw [hu, Finset.insert_val_of_notMem (by decide), Finset.singleton_val,
            Multiset.map_cons, Multiset.map_singleton]; rfl
        have hDg' : branchingDatum g =
            {x ::ₘ Multiset.replicate (k - x) 1,
              ((ν 0).map (· / d₀)).map (d₀ * ·),
              ((ν 1).map (· / d₀)).map (d₀ * ·)} := by
          rw [hDg, hmap_fin2, map_mul_div_eq_self hd₀_ν0, map_mul_div_eq_self hd₀_ν1,
            Multiset.filter_add, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
            ← Multiset.cons_zero (x ::ₘ _), ← Multiset.cons_zero (ν 1)]
          simp only [Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_zero,
            hP_rep, hP_x, hP_ν 0, hP_ν 1, ite_true, ite_false, Multiset.add_zero,
            Multiset.singleton_add, Multiset.zero_add]
          rfl
        exact part_le_of_three_branchValues g (r := d₀) (k := k / d₀) hd2
          (by rw [hg_deg, Nat.mul_div_cancel' hd₀_dvd_k]) hDg' x (Multiset.mem_cons_self _ _)
  · rintro ⟨⟨ν, hν_props, hν_sum⟩, hgcd⟩
    have hsum2 : ν 0 + ν 1 = α := by simpa [Fin.sum_univ_two] using hν_sum
    have hcard2 : (ν 0).card + (ν 1).card = x + 1 := by rw [← Multiset.card_add, hsum2, hcard]
    obtain ⟨g, hg_deg, hg_bv, hf0, hf1, hfinf⟩ := exists_belyi_of_gcd_le (by omega) hx
      (hν_props 0).1 (hν_props 0).2 (hν_props 1).1 (hν_props 1).2 hcard2 (by rwa [hsum2])
    have hreal := square_realizable_of_three_points g hg_deg
      (fun h ↦ zero_ne_one (OnePoint.coe_injective h))
      (OnePoint.coe_ne_infty (0 : ℂ)) (OnePoint.coe_ne_infty (1 : ℂ))
      hg_bv hf0 hf1 hfinf (by rw [hsum2]; exact exists_one_lt_of_card_lt_sum (by omega))
    simpa [hsum2, Multiset.map_cons, Multiset.map_replicate] using hreal

private lemma canSplitInto_two_and_gcd_of_eq_k {k b c : ℕ} (hb : 0 < b) (hc : 0 < c)
    (hbc : b + c = k) :
    CanSplitInto 2 k {k, b, c} ∧ 2 ≤ k / ({k, b, c} : Multiset ℕ).fold Nat.gcd 0 := by
  refine ⟨⟨![{k}, {b, c}], fun i ↦ by
    fin_cases i
    · exact ⟨by simp, fun a ha ↦ by simp at ha; omega⟩
    · exact ⟨by simp [hbc], fun a ha ↦ by simp at ha; omega⟩,
    by simp [Fin.sum_univ_two, Multiset.insert_eq_cons, Multiset.cons_swap]⟩, ?_⟩
  set d₀ := ({k, b, c} : Multiset ℕ).fold Nat.gcd 0
  have hd_b : d₀ ∣ b := fold_gcd_dvd_of_mem (by simp)
  have hd_c : d₀ ∣ c := fold_gcd_dvd_of_mem (by simp)
  exact (Nat.le_div_iff_mul_le (Nat.pos_of_dvd_of_pos hd_b hb)).mpr
    (by have := Nat.le_of_dvd hb hd_b; have := Nat.le_of_dvd hc hd_c; omega)

/-- For $k \ge 3$ and positive integers $\alpha_1, \alpha_2, \alpha_3$ summing to $2k$, the
degree-$2k$ branching datum $\{[\alpha_1, \alpha_2, \alpha_3], [2, \ldots, 2], [2, \ldots, 2, 4]\}$
is realized by a rational map on the Riemann sphere if and only if one of
$\alpha_1, \alpha_2, \alpha_3$ equals $k$. -/
theorem isRealizableOnSphere_two_k_triple_iff {k α₁ α₂ α₃ : ℕ} (hk : 3 ≤ k)
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hα₃ : 0 < α₃) (hsum : α₁ + α₂ + α₃ = 2 * k) :
    IsRealizableOnSphere (2 * k)
      {{α₁, α₂, α₃}, Multiset.replicate k 2, 4 ::ₘ Multiset.replicate (k - 2) 2} ↔
      α₁ = k ∨ α₂ = k ∨ α₃ = k := by
  have hpos : ∀ a ∈ ({α₁, α₂, α₃} : Multiset ℕ), 0 < a := fun a ha ↦ by
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> assumption
  have hgen := isRealizableOnSphere_two_k_general_iff (k := k) (x := 2) hk (by omega) (by omega)
    (α := {α₁, α₂, α₃}) (by simp) (by simp [← add_assoc, hsum]) hpos
  rw [show 2 * 2 = 4 from rfl] at hgen; rw [hgen]
  constructor
  · rintro ⟨⟨ν, hν, hν_sum⟩, -⟩
    have hsum2 : ν 0 + ν 1 = {α₁, α₂, α₃} := by simpa [Fin.sum_univ_two] using hν_sum
    have hcards : (ν 0).card + (ν 1).card = 3 := by simpa using congrArg Multiset.card hsum2
    have hcp : ∀ i : Fin 2, 1 ≤ (ν i).card := fun i ↦
      Multiset.card_pos.mpr fun h0 ↦ by have := (hν i).1; rw [h0, Multiset.sum_zero] at this; omega
    have := hcp 0; have := hcp 1
    have hk_mem : k ∈ ({α₁, α₂, α₃} : Multiset ℕ) := by
      rcases (by omega : (ν 0).card = 1 ∨ (ν 1).card = 1) with h1 | h1
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
        have hak : a = k := by simpa [ha] using (hν 0).1
        rw [← hsum2, Multiset.mem_add, ha, hak]; exact Or.inl (Multiset.mem_singleton_self k)
      · obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp h1
        have hak : a = k := by simpa [ha] using (hν 1).1
        rw [← hsum2, Multiset.mem_add, ha, hak]; exact Or.inr (Multiset.mem_singleton_self k)
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hk_mem
    rcases hk_mem with h | h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inr (Or.inr h.symm)
  · rintro (rfl | rfl | rfl)
    · exact canSplitInto_two_and_gcd_of_eq_k hα₂ hα₃ (by omega)
    · rw [show ({α₁, α₂, α₃} : Multiset ℕ) = {α₂, α₁, α₃} by
        simp [Multiset.insert_eq_cons, Multiset.cons_swap]]
      exact canSplitInto_two_and_gcd_of_eq_k hα₁ hα₃ (by omega)
    · rw [show ({α₁, α₂, α₃} : Multiset ℕ) = {α₃, α₁, α₂} by
        simp only [Multiset.insert_eq_cons, ← Multiset.cons_zero]
        rw [Multiset.cons_swap α₂ α₃, Multiset.cons_swap α₁ α₃]]
      exact canSplitInto_two_and_gcd_of_eq_k hα₁ hα₂ (by omega)

/-! ### Example 3.1 (Degree 9) -/

/-- For integers $0 < \alpha_3 \le \alpha_2 \le \alpha_1$ with $\alpha_1 + \alpha_2 + \alpha_3 = 5$,
the degree-$9$ branching datum $\{[\alpha_1, \alpha_2, \alpha_3, 2, 2], [3, 3, 3], [3, 3, 3]\}$ is
realized by a rational map on the Riemann sphere if and only if $\alpha_1 = 3$. -/
theorem example_deg_nine_iff {α₁ α₂ α₃ : ℕ}
    (hα₃ : 0 < α₃) (hle₂₃ : α₃ ≤ α₂) (hle₁₂ : α₂ ≤ α₁) (hsum : α₁ + α₂ + α₃ = 5) :
    IsRealizableOnSphere 9
      {{α₁, α₂, α₃, 2, 2}, {3, 3, 3}, {3, 3, 3}} ↔ α₁ = 3 := by
  constructor
  · rintro ⟨f, hdeg, hD⟩
    rw [show ({3, 3, 3} : Multiset ℕ) = ({1, 1, 1} : Multiset ℕ).map (3 * ·) by decide] at hD
    have hsplit : CanSplitInto 3 3 {α₁, α₂, α₃, 2, 2} :=
      canSplitInto_of_three_branchValues f (r := 3) (k := 3) (by omega) hdeg hD
    rcases (by omega : α₁ = 3 ∨ (α₁ = 2 ∧ α₂ = 2 ∧ α₃ = 1)) with h3 | ⟨rfl, rfl, rfl⟩
    · exact h3
    · have := card_filter_odd_ge_of_canSplitInto hsplit (by decide : Odd 3)
      have : (({2, 2, 1, 2, 2} : Multiset ℕ).filter Odd).card = 1 := by decide
      omega
  · rintro rfl
    obtain ⟨rfl, rfl⟩ : α₂ = 1 ∧ α₃ = 1 := by omega
    obtain ⟨g, hdeg, hbv, hf0, hf1, hfinf⟩ := exists_belyi_of_gcd_le (k := 3) (x := 2)
      (a := {3}) (b := {2, 1}) (by omega) (by omega) (by decide)
      (fun p hp ↦ by simp at hp; omega) (by decide) (fun p hp ↦ by simp at hp; omega)
      (by decide) (by decide)
    have hreal := cube_belyi_realizable g hdeg hbv hf0 hf1 hfinf ⟨3, by simp, by omega⟩
    rwa [show ({3} : Multiset ℕ) + {2, 1} + (2 ::ₘ Multiset.replicate (3 - 2) 1) =
        {3, 1, 1, 2, 2} by decide,
      show Multiset.replicate 3 3 = ({3, 3, 3} : Multiset ℕ) by decide] at hreal

/-! ### Explicit Degree-5 Permutation Triple for Example 3.2 Case 2 -/

private lemma fullCycleType_of_orbitMap {n c : ℕ} (σ : Equiv.Perm (Fin n)) (m : Fin n → Fin c)
    (hinv : ∀ x, m (σ x) = m x)
    (hback : ∀ x y, m x = m y → ∃ k : Fin n, (σ ^ k.val) x = y) :
    Equiv.Perm.fullCycleType σ =
      (Finset.univ.image m).val.map fun j ↦ (Finset.univ.filter fun x ↦ m x = j).card := by
  have hinv_inv : ∀ x, m (σ⁻¹ x) = m x := fun x ↦ by
    have := hinv (σ⁻¹ x)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at this
    exact this.symm
  have hpow : ∀ (k : ℤ) (x : Fin n), m ((σ ^ k) x) = m x := fun k ↦ by
    induction k using Int.induction_on with
    | zero => intro x; simp
    | succ k ih => intro x; rw [zpow_add_one, Equiv.Perm.mul_apply, ih, hinv]
    | pred k ih => intro x; rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, hinv_inv]
  have hm : ∀ x y, σ.SameCycle x y ↔ m x = m y := fun x y ↦
    ⟨fun ⟨k, hk⟩ ↦ hk ▸ (hpow k x).symm, fun hxy ↦ by
      obtain ⟨k, hk⟩ := hback x y hxy
      exact ⟨(k.val : ℤ), by simpa [zpow_natCast] using hk⟩⟩
  rw [Equiv.Perm.fullCycleType_eq_map_card_filter σ m hm]
  refine Multiset.map_congr ?_ fun j _ ↦ by
    congr 1; exact Finset.filter_congr_decidable _ _ _
  congr 1; ext j; simp

private lemma minimalPeriod_eq_of_perm {α : Type*} (σ : Equiv.Perm α) (x : α) (n : ℕ)
    (hn : 0 < n) (hpow : (σ ^ n) x = x) (hlt : ∀ k : Fin n, 0 < k.val → (σ ^ k.val) x ≠ x) :
    Function.minimalPeriod (⇑σ) x = n := by
  have hper : Function.IsPeriodicPt (⇑σ) n x := by
    rwa [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
  have hle : Function.minimalPeriod (⇑σ) x ≤ n := hper.minimalPeriod_le hn
  have hpos : 0 < Function.minimalPeriod (⇑σ) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts (Function.mem_periodicPts.mpr ⟨n, hn, hper⟩)
  by_contra hne
  have hmp : (σ ^ Function.minimalPeriod (⇑σ) x) x = x := by
    rw [Equiv.Perm.coe_pow]; exact Function.iterate_minimalPeriod
  exact hlt ⟨Function.minimalPeriod (⇑σ) x, lt_of_le_of_ne hle hne⟩ hpos hmp

private def ex32σ0 : Equiv.Perm (Fin 5) :=
  ⟨![1, 2, 0, 4, 3], ![2, 0, 1, 4, 3], by decide, by decide⟩

private def ex32σ1 : Equiv.Perm (Fin 5) :=
  ⟨![2, 4, 3, 0, 1], ![3, 4, 0, 2, 1], by decide, by decide⟩

private def ex32σinf : Equiv.Perm (Fin 5) :=
  ⟨![4, 3, 2, 1, 0], ![4, 3, 2, 1, 0], by decide, by decide⟩

private def ex32Triple : TauCeti.PermutationTriple 5 where
  σ0 := ex32σ0
  σ1 := ex32σ1
  σinf := ex32σinf
  product_eq_one := by decide

private lemma ex32Triple_isConnected : ex32Triple.IsConnected := by
  rw [TauCeti.PermutationTriple.isConnected_iff]
  refine ⟨by norm_num, ⟨fun i j ↦ ?_⟩⟩
  have h0_reach : ∀ x : Fin 5, ∃ g : ex32Triple.monodromyGroup, g • (0 : Fin 5) = x := fun x ↦ by
    fin_cases x
    · exact ⟨1, rfl⟩
    · exact ⟨⟨ex32Triple.σ0, ex32Triple.σ0_mem_monodromyGroup⟩, by decide⟩
    · exact ⟨⟨ex32Triple.σ1, ex32Triple.σ1_mem_monodromyGroup⟩, by decide⟩
    · exact ⟨⟨ex32Triple.σ1 * ex32Triple.σ1,
        mul_mem ex32Triple.σ1_mem_monodromyGroup ex32Triple.σ1_mem_monodromyGroup⟩, by decide⟩
    · exact ⟨⟨ex32Triple.σ1 * ex32Triple.σ0,
        mul_mem ex32Triple.σ1_mem_monodromyGroup ex32Triple.σ0_mem_monodromyGroup⟩, by decide⟩
  obtain ⟨gi, hgi⟩ := h0_reach i; obtain ⟨gj, hgj⟩ := h0_reach j
  exact ⟨gj * gi⁻¹, by rw [mul_smul, ← hgi, inv_smul_smul, hgj]⟩

private lemma ex32Triple_fullCycleType_σ0 : Equiv.Perm.fullCycleType ex32Triple.σ0 = {3, 2} := by
  rw [fullCycleType_of_orbitMap ex32Triple.σ0 (![0, 0, 0, 1, 1] : Fin 5 → Fin 2)
    (by decide) (by decide)]; decide

private lemma ex32Triple_fullCycleType_σ1 : Equiv.Perm.fullCycleType ex32Triple.σ1 = {3, 2} := by
  rw [fullCycleType_of_orbitMap ex32Triple.σ1 (![0, 1, 0, 0, 1] : Fin 5 → Fin 2)
    (by decide) (by decide)]; decide

private lemma ex32Triple_fullCycleType_σinf :
    Equiv.Perm.fullCycleType ex32Triple.σinf = {2, 2, 1} := by
  rw [fullCycleType_of_orbitMap ex32Triple.σinf (![0, 1, 2, 1, 0] : Fin 5 → Fin 3)
    (by decide) (by decide)]; decide

private lemma ex32Triple_trivialOrbifoldCoverings : HasTrivialOrbifoldCoverings ex32Triple := by
  intro F γ₀ γ₁ π hne htrans hπ0 hπ1 hper0 hper1 hperinf
  have hmp0_2 := minimalPeriod_eq_of_perm ex32Triple.σ0 2 3 (by omega) (by decide) (by decide)
  have hmp0_4 := minimalPeriod_eq_of_perm ex32Triple.σ0 4 2 (by omega) (by decide) (by decide)
  have hmp1_0 := minimalPeriod_eq_of_perm ex32Triple.σ1 0 3 (by omega) (by decide) (by decide)
  have hmp1_1 := minimalPeriod_eq_of_perm ex32Triple.σ1 1 2 (by omega) (by decide) (by decide)
  have hmpinf_2 := minimalPeriod_eq_of_perm ex32Triple.σinf 2 1 (by omega) (by decide) (by decide)
  have hmpinf_0 := minimalPeriod_eq_of_perm ex32Triple.σinf 0 2 (by omega) (by decide) (by decide)
  obtain ⟨y_init⟩ := hne
  have hex2 : ∃ y : F, π y = 2 := by
    cases h : π y_init using Fin.cases with
    | zero => exact ⟨γ₁ y_init, by rw [hπ1, h]; decide⟩
    | succ i =>
      fin_cases i
      · exact ⟨γ₀ y_init, by rw [hπ0, h]; decide⟩
      · exact ⟨y_init, h⟩
      · exact ⟨γ₁ (γ₁ y_init), by rw [hπ1, hπ1, h]; decide⟩
      · exact ⟨γ₁ (γ₁ (γ₀ y_init)), by rw [hπ1, hπ1, hπ0, h]; decide⟩
  obtain ⟨y, hy⟩ := hex2
  let p₂ : F := y; let p₀ : F := γ₀ y; let p₁ : F := γ₀ p₀
  let p₄ : F := γ₁ p₁; let p₃ : F := γ₁ p₂
  have hπp₂ : π p₂ = 2 := hy
  have hπp₀ : π p₀ = 0 := by rw [hπ0, hπp₂]; decide
  have hπp₁ : π p₁ = 1 := by rw [hπ0, hπp₀]; decide
  have hπp₄ : π p₄ = 4 := by rw [hπ1, hπp₁]; decide
  have hπp₃ : π p₃ = 3 := by rw [hπ1, hπp₂]; decide
  have hγ₀p₁ : γ₀ p₁ = p₂ := by
    have h := hper0 p₂; rw [hπp₂, hmp0_2] at h
    simpa [p₁, p₀, pow_succ', Equiv.Perm.mul_apply] using h
  have hγ₁p₀ : γ₁ p₀ = p₂ := by
    have h := hperinf p₂; rw [hπp₂, hmpinf_2, pow_one] at h
    have h' := congrArg (fun z ↦ (γ₁ * γ₀) z) h
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply] at h'; exact h'.symm
  have hγ₁p₃ : γ₁ p₃ = p₀ := by
    have h := hper1 p₀; rw [hπp₀, hmp1_0] at h
    have h' : γ₁ (γ₁ (γ₁ p₀)) = p₀ := by simpa [pow_succ', Equiv.Perm.mul_apply] using h
    rwa [hγ₁p₀] at h'
  have hγ₁p₄ : γ₁ p₄ = p₁ := by
    have h := hper1 p₁; rw [hπp₁, hmp1_1] at h
    simpa [p₄, pow_succ', Equiv.Perm.mul_apply] using h
  have hγ₀p₄ : γ₀ p₄ = p₃ := by
    have h := hperinf p₀; rw [hπp₀, hmpinf_0] at h
    have h' := congrArg (fun z ↦ ((γ₁ * γ₀) ^ 2) z) h
    rw [← Equiv.Perm.mul_apply, inv_pow, mul_inv_cancel, Equiv.Perm.one_apply] at h'
    have h'' : γ₁ (γ₀ (γ₁ (γ₀ p₀))) = p₀ := by
      simpa [pow_succ', Equiv.Perm.mul_apply] using h'.symm
    exact γ₁.injective (h''.trans hγ₁p₃.symm)
  have hγ₀p₃ : γ₀ p₃ = p₄ := by
    have h := hper0 p₄; rw [hπp₄, hmp0_4] at h
    have h' : γ₀ (γ₀ p₄) = p₄ := by simpa [pow_succ', Equiv.Perm.mul_apply] using h
    rwa [hγ₀p₄] at h'
  let q : Fin 5 → F := ![p₀, p₁, p₂, p₃, p₄]
  have hπq : ∀ i : Fin 5, π (q i) = i := fun i ↦ by fin_cases i <;> assumption
  have hq0 : ∀ i : Fin 5, γ₀ (q i) = q (ex32Triple.σ0 i) := fun i ↦ by
    fin_cases i <;> simp [q, ex32Triple, ex32σ0, p₀, p₁, p₂, hγ₀p₁, hγ₀p₃, hγ₀p₄]
  have hq1 : ∀ i : Fin 5, γ₁ (q i) = q (ex32Triple.σ1 i) := fun i ↦ by
    fin_cases i <;> simp [q, ex32Triple, ex32σ1, p₃, p₄, hγ₁p₀, hγ₁p₃, hγ₁p₄]
  have hstab : ∀ g ∈ Subgroup.closure ({γ₀, γ₁} : Set (Equiv.Perm F)),
      ∀ x : F, x ∈ Set.range q ↔ g x ∈ Set.range q := by
    intro g hg
    refine Subgroup.closure_induction
      (p := fun g _ ↦ ∀ x : F, x ∈ Set.range q ↔ g x ∈ Set.range q) ?_ ?_ ?_ ?_ hg
    · rintro g (hg | hg) x
      · rw [hg]
        refine ⟨fun ⟨i, hi⟩ ↦ ⟨ex32Triple.σ0 i, hi ▸ (hq0 i).symm⟩, fun ⟨i, hi⟩ ↦
          ⟨ex32Triple.σ0⁻¹ i, γ₀.injective ?_⟩⟩
        rw [hq0, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hi]
      · rw [hg]
        refine ⟨fun ⟨i, hi⟩ ↦ ⟨ex32Triple.σ1 i, hi ▸ (hq1 i).symm⟩, fun ⟨i, hi⟩ ↦
          ⟨ex32Triple.σ1⁻¹ i, γ₁.injective ?_⟩⟩
        rw [hq1, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply, hi]
    · intro x; simp
    · intro a b _ _ iha ihb x; exact (ihb x).trans (iha (b x))
    · intro a _ iha x; simpa using (iha (a⁻¹ x)).symm
  have hrange : ∀ z : F, z ∈ Set.range q := fun z ↦ by
    obtain ⟨⟨g, hg⟩, hgz⟩ := htrans.exists_smul_eq p₂ z
    change g p₂ = z at hgz
    rw [← hgz]; exact (hstab g hg p₂).mp ⟨2, rfl⟩
  exact Function.bijective_iff_has_inverse.mpr ⟨q, fun z ↦ by
    obtain ⟨i, rfl⟩ := hrange z; rw [hπq i], hπq⟩

/-! ### Example 3.2 (Degree 15) -/

/-- For integers $0 < \alpha_3 \le \alpha_2 \le \alpha_1$ with $\alpha_1 + \alpha_2 + \alpha_3 = 7$,
the degree-$15$ branching datum
$\{[\alpha_1, \alpha_2, \alpha_3, 2, 2, 2, 2], [3, 3, 3, 3, 3], [3, 3, 3, 3, 3]\}$ is realized by
a rational map on the Riemann sphere if and only if $\alpha_1 = 5$ or $\alpha_1 = \alpha_2 = 3$. -/
theorem example_deg_fifteen_iff {α₁ α₂ α₃ : ℕ}
    (hα₃ : 0 < α₃) (hle₂₃ : α₃ ≤ α₂) (hle₁₂ : α₂ ≤ α₁) (hsum : α₁ + α₂ + α₃ = 7) :
    IsRealizableOnSphere 15
      {{α₁, α₂, α₃, 2, 2, 2, 2}, {3, 3, 3, 3, 3}, {3, 3, 3, 3, 3}} ↔
      α₁ = 5 ∨ (α₁ = 3 ∧ α₂ = 3) := by
  constructor
  · rintro ⟨f, hdeg, hD⟩
    rw [show ({3, 3, 3, 3, 3} : Multiset ℕ) = ({1, 1, 1, 1, 1} : Multiset ℕ).map (3 * ·) by
      decide] at hD
    have hsplit : CanSplitInto 3 5 {α₁, α₂, α₃, 2, 2, 2, 2} :=
      canSplitInto_of_three_branchValues f (r := 3) (k := 5) (by omega) hdeg hD
    have hcases : α₁ = 5 ∨ (α₁ = 3 ∧ α₂ = 3) ∨
        (α₁ = 4 ∧ α₂ = 2 ∧ α₃ = 1) ∨ (α₁ = 3 ∧ α₂ = 2 ∧ α₃ = 2) := by omega
    rcases hcases with h5 | h33 | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact Or.inl h5
    · exact Or.inr h33
    · have := card_filter_odd_ge_of_canSplitInto hsplit (by decide : Odd 5)
      have : (({4, 2, 1, 2, 2, 2, 2} : Multiset ℕ).filter Odd).card = 1 := by decide
      omega
    · have := card_filter_odd_ge_of_canSplitInto hsplit (by decide : Odd 5)
      have : (({3, 2, 2, 2, 2, 2, 2} : Multiset ℕ).filter Odd).card = 1 := by decide
      omega
  · rintro (rfl | ⟨rfl, rfl⟩)
    · obtain ⟨rfl, rfl⟩ : α₂ = 1 ∧ α₃ = 1 := by omega
      obtain ⟨g, hdeg, hbv, hf0, hf1, hfinf⟩ := exists_belyi_of_gcd_le (k := 5) (x := 5)
        (a := {2, 2, 1}) (b := {2, 2, 1}) (by omega) (by omega) (by decide)
        (fun p hp ↦ by simp at hp; omega) (by decide) (fun p hp ↦ by simp at hp; omega)
        (by decide) (by decide)
      have hreal := cube_belyi_realizable g hdeg hbv hf0 hf1 hfinf ⟨5, by simp, by omega⟩
      rwa [show ({2, 2, 1} : Multiset ℕ) + {2, 2, 1} + (5 ::ₘ Multiset.replicate (5 - 5) 1) =
          {5, 1, 1, 2, 2, 2, 2} by decide,
        show Multiset.replicate 5 3 = ({3, 3, 3, 3, 3} : Multiset ℕ) by decide] at hreal
    · obtain rfl : α₃ = 1 := by omega
      obtain ⟨g, hdeg, hbv, hf0, hf1, hfinf⟩ := exists_rationalMap_of_hasTrivialOrbifoldCoverings
        ex32Triple ex32Triple_isConnected ex32Triple_trivialOrbifoldCoverings
      rw [ex32Triple_fullCycleType_σ0] at hf0
      rw [ex32Triple_fullCycleType_σ1] at hf1
      rw [ex32Triple_fullCycleType_σinf] at hfinf
      have hreal := cube_belyi_realizable g hdeg hbv hf0 hf1 hfinf ⟨3, by simp, by omega⟩
      rwa [show ({3, 2} : Multiset ℕ) + {3, 2} + {2, 2, 1} = {3, 3, 1, 2, 2, 2, 2} by decide,
        show Multiset.replicate 5 3 = ({3, 3, 3, 3, 3} : Multiset ℕ) by decide] at hreal

/-! ### Non-Vacuity Witnesses on the Riemann Sphere -/

private lemma isSphereCandidateDatum_of_symm_triple {d : ℕ} {μ₁ μ₂ : Multiset ℕ}
    (hd : 2 ≤ d) (h1 : IsNontrivialPartition d μ₁) (h2 : IsNontrivialPartition d μ₂)
    (hrh : totalBranching {μ₁, μ₂, μ₂} = 2 * d - 2) :
    IsSphereCandidateDatum d {μ₁, μ₂, μ₂} := by
  rw [isSphereCandidateDatum_iff]
  refine ⟨hd, fun μ hμ ↦ ?_, hrh⟩
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hμ
  rcases hμ with rfl | rfl | rfl <;> assumption

/-- Non-vacuity witness: `{[2, 2], [2, 2], [2, 2]}` is realizable in degree 4 on $S^2$. -/
theorem isRealizableOnSphere_deg_four_witness :
    IsRealizableOnSphere 4 {{2, 2}, {2, 2}, {2, 2}} := by
  simpa [show Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) by decide] using
    (isRealizableOnSphere_two_k_pair_iff (k := 2) (α₁ := 2) (α₂ := 2)
      (by omega) (by omega)).mpr ⟨rfl, rfl⟩

/-- Non-vacuity witness: `{[3, 2, 1], [2, 2, 2], [4, 2]}` is realizable in degree 6 on $S^2$. -/
theorem isRealizableOnSphere_deg_six_witness :
    IsRealizableOnSphere 6 {{3, 2, 1}, {2, 2, 2}, {4, 2}} := by
  simpa [show Multiset.replicate 3 2 = ({2, 2, 2} : Multiset ℕ) by decide,
    show (4 ::ₘ Multiset.replicate (3 - 2) 2) = ({4, 2} : Multiset ℕ) by decide] using
    (isRealizableOnSphere_two_k_triple_iff (k := 3) (α₁ := 3) (α₂ := 2) (α₃ := 1)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mpr (Or.inl rfl)

/-- Non-vacuity witness: `{[3, 3, 1, 2, 2, 2, 2], [3, 3, 3, 3, 3], [3, 3, 3, 3, 3]}` is
realizable in degree 15 on $S^2$. -/
theorem isRealizableOnSphere_deg_fifteen_witness :
    IsRealizableOnSphere 15
      {{3, 3, 1, 2, 2, 2, 2}, {3, 3, 3, 3, 3}, {3, 3, 3, 3, 3}} :=
  (example_deg_fifteen_iff (α₁ := 3) (α₂ := 3) (α₃ := 1)
    (by omega) (by omega) (by omega) (by omega)).mpr (Or.inr ⟨rfl, rfl⟩)

/-- Non-vacuity witness: `{[3, 1], [2, 2], [2, 2]}` is an exceptional degree-4 candidate branching
datum on $S^2$. -/
theorem isExceptionalOnSphere_deg_four_witness :
    IsExceptionalOnSphere 4 {{3, 1}, {2, 2}, {2, 2}} := by
  refine ⟨isSphereCandidateDatum_of_symm_triple (by omega)
    ⟨by decide, fun a ha ↦ by simp at ha; omega, ⟨3, by simp, by omega⟩⟩
    ⟨by decide, fun a ha ↦ by simp at ha; omega, ⟨2, by simp, by omega⟩⟩ (by decide),
    fun hreal ↦ ?_⟩
  have := (isRealizableOnSphere_two_k_pair_iff (k := 2) (α₁ := 3) (α₂ := 1)
    (by omega) (by omega)).mp <| by
      simpa [show Multiset.replicate 2 2 = ({2, 2} : Multiset ℕ) by decide] using hreal
  omega

/-- Non-vacuity witness: `{[2, 2, 1, 2, 2], [3, 3, 3], [3, 3, 3]}` is an exceptional degree-9
candidate branching datum on $S^2$. -/
theorem isExceptionalOnSphere_deg_nine_witness :
    IsExceptionalOnSphere 9 {{2, 2, 1, 2, 2}, {3, 3, 3}, {3, 3, 3}} := by
  refine ⟨isSphereCandidateDatum_of_symm_triple (by omega)
    ⟨by decide, fun a ha ↦ by simp at ha; omega, ⟨2, by simp, by omega⟩⟩
    ⟨by decide, fun a ha ↦ by simp at ha; omega, ⟨3, by simp, by omega⟩⟩ (by decide),
    fun hreal ↦ ?_⟩
  have := (example_deg_nine_iff (α₁ := 2) (α₂ := 2) (α₃ := 1)
    (by omega) (by omega) (by omega) (by omega)).mp hreal
  omega

/-- Non-vacuity witness: `{[4, 2, 1, 2, 2, 2, 2], [3, 3, 3, 3, 3], [3, 3, 3, 3, 3]}` is an
exceptional degree-15 candidate branching datum on $S^2$. -/
theorem isExceptionalOnSphere_deg_fifteen_witness :
    IsExceptionalOnSphere 15
      {{4, 2, 1, 2, 2, 2, 2}, {3, 3, 3, 3, 3}, {3, 3, 3, 3, 3}} := by
  refine ⟨isSphereCandidateDatum_of_symm_triple (by omega)
    ⟨by decide, fun a ha ↦ by simp at ha; omega, ⟨4, by simp, by omega⟩⟩
    ⟨by decide, fun a ha ↦ by simp at ha; omega, ⟨3, by simp, by omega⟩⟩ (by decide),
    fun hreal ↦ ?_⟩
  have := (example_deg_fifteen_iff (α₁ := 4) (α₂ := 2) (α₃ := 1)
    (by omega) (by omega) (by omega) (by omega)).mp hreal
  omega

end Papers.arxiv_2401_06956
