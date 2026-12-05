module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irena Hrastnik Ladinek, "Optimal
   $L(2,1)$-labeling of certain strong graph bundles cycles over cycles", arXiv:2411.18992,
   https://arxiv.org/abs/2411.18992. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_18992.ModularArithmetic
public import Papers.arxiv_2411_18992.BundlePreliminaries

import Mathlib.Tactic.Ring

/-!
# $L(2,1)$-Labelings of Spanning Strong Products $P_m \boxtimes C_n$ and $P_m \boxtimes P_n$

This module formalizes Step 1 of the proof of Theorem 3.1 from Irena Hrastnik Ladinek's
*Optimal $L(2,1)$-labeling of certain strong graph bundles cycles over cycles* (`arXiv:2411.18992`),
together with the spanning-subgraph restriction to $P_m \boxtimes P_n$ and the $P_{13} \boxtimes
P_{11}$ example. All results are verified under standard Lean axioms.

## Main declarations

* **Modular separation on `pathGraph m ⊠ cycleGraph n`**: `fLabel_adj_pathProd_cycle`,
  `fLabel_dist2_pathProd_cycle`, `fLabel_isL21Labeling_pathProd_cycle`,
  `fLabel_hasL21Span_pathProd_cycle`, `gLabel_adj_pathProd_cycle`,
  `gLabel_dist2_pathProd_cycle`, `gLabel_isL21Labeling_pathProd_cycle`,
  `gLabel_hasL21Span_pathProd_cycle`, `pathProd_cycle_lambdaNumber_le_ten`.
* **Spanning restriction to `pathGraph m ⊠ pathGraph n`**:
  `pathGraph_strongProd_le_cycleGraph`, `pathProd_path_le_cyclicCycleBundle`,
  `fLabel_adj_pathProd_path`, `fLabel_dist2_pathProd_path`,
  `fLabel_isL21Labeling_pathProd_path`, `fLabel_hasL21Span_pathProd_path`,
  `gLabel_adj_pathProd_path`, `gLabel_dist2_pathProd_path`,
  `gLabel_isL21Labeling_pathProd_path`, `gLabel_hasL21Span_pathProd_path`,
  `pathProd_path_lambdaNumber_le_ten`.
* **Concrete $P_{13} \boxtimes P_{11}$ and $P_{13} \boxtimes C_{11}$ instances**:
  `path13_strongProd_path11_isL21Labeling_fOne`,
  `path13_strongProd_path11_isL21Labeling_fTwo`,
  `path13_strongProd_path11_isL21Labeling_gOne`,
  `path13_strongProd_path11_isL21Labeling_gTwo`,
  `path13_strongProd_cycle11_lambdaNumber_le_ten`,
  `path13_strongProd_path11_lambdaNumber_le_ten`.

## Source correspondence

`main.tex`:
* Section 3, Step 1 of `\label{izrek1}` (`main.tex` lines 190--218): `fLabel_adj_pathProd_cycle`,
  `fLabel_dist2_pathProd_cycle`, `fLabel_isL21Labeling_pathProd_cycle`, and the analogous
  declarations for `gLabel`.
* Section 3, Example and Figure `\ref{slika1}` (`main.tex` lines 295--298, 597--601):
  `pathGraph_strongProd_le_cycleGraph`, `fLabel_isL21Labeling_pathProd_path`,
  `gLabel_isL21Labeling_pathProd_path`, and the `P_{13} \boxtimes P_{11}` instances.

## Formalization Notes

None for the declarations formalized in this module.
-/

public section

namespace Papers.arxiv_2411_18992

open SimpleGraph

/-! ### 1. Private Modular-Separation Helpers -/

private lemma two_le_of_pos_of_eleven_dvd {n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n) :
    2 ≤ n := by
  obtain ⟨q, rfl⟩ := hn_dvd
  omega

private lemma linear_emod_eleven_shift {n : ℕ} (hn_dvd : 11 ∣ n) (c₁ c₂ j₂ j d₂ : ℤ)
    (hj₂ : j₂ = (j + d₂) % (n : ℤ)) :
    (c₁ + c₂ * j₂) % 11 = (c₁ + c₂ * (j + d₂)) % 11 := by
  rw [hj₂, Int.add_emod, Int.mul_emod, emod_eleven_eq_of_dvd hn_dvd,
    ← Int.mul_emod, ← Int.add_emod]

private lemma linear_label_natAbs_sub_ge {n p : ℕ} (hn_dvd : 11 ∣ n)
    {u w : ℕ} {c₁ c₂ i₁ i₂ j₁ j₂ d₁ d₂ : ℤ}
    (hu : (u : ℤ) = (c₁ * i₁ + c₂ * j₁) % 11)
    (hw : (w : ℤ) = (c₁ * i₂ + c₂ * j₂) % 11)
    (hi : i₂ = i₁ + d₁) (hj : j₂ = (j₁ + d₂) % (n : ℤ)) (hp : 1 ≤ p)
    (hlo : (p : ℤ) ≤ |c₁ * d₁ + c₂ * d₂| % 11)
    (hhi : |c₁ * d₁ + c₂ * d₂| % 11 ≤ 11 - (p : ℤ)) :
    p ≤ ((u : ℤ) - (w : ℤ)).natAbs := by
  let x : ℤ := c₁ * i₁ + c₂ * j₁
  let y : ℤ := c₁ * (i₁ + d₁) + c₂ * (j₁ + d₂)
  have hu' : (u : ℤ) = x % 11 := hu
  have hw' : (w : ℤ) = y % 11 := by
    rw [hw, hi]
    exact linear_emod_eleven_shift hn_dvd (c₁ * (i₁ + d₁)) c₂ j₂ j₁ d₂ hj
  have hxy : |x - y| = |c₁ * d₁ + c₂ * d₂| := by
    have hsub : x - y = -(c₁ * d₁ + c₂ * d₂) := by dsimp [x, y]; ring
    rw [hsub, abs_neg]
  have hcor := corollary_one_sufficient x y 11 p (by decide) (by exact_mod_cast hp)
    (hxy.symm ▸ hlo) (hxy.symm ▸ hhi)
  rw [← hu', ← hw', ← Int.natCast_natAbs] at hcor
  exact Int.ofNat_le.mp hcor

/-! ### 2. $L(2,1)$-Labelings `fLabel a` and `gLabel a` on `pathGraph m ⊠ cycleGraph n` -/

section PathProdCycle

/-- Adjacent vertices in `pathGraph m ⊠ cycleGraph n` receive `fLabel a` labels differing by at
least `2` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem fLabel_adj_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v w : Fin m × Fin n}
    (hadj : (pathGraph m ⊠ cycleGraph n).Adj v w) :
    2 ≤ ((fLabel a v : ℤ) - (fLabel a w : ℤ)).natAbs := by
  obtain ⟨i', j', hi', hj', hne, hw1, hw2⟩ :=
    pathProd_cycle_adj_exists_shifts (two_le_of_pos_of_eleven_dvd hn_pos hn_dvd) hadj
  obtain ⟨hlo, hhi⟩ := step1_adj_diff_bounds ha hi' hj' hne
  exact linear_label_natAbs_sub_ge hn_dvd (coe_fLabel a v) (coe_fLabel a w)
    hw1 hw2 (by decide) hlo (by omega)

/-- Vertices at extended distance `2` in `pathGraph m ⊠ cycleGraph n` receive `fLabel a` labels
differing by at least `1` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem fLabel_dist2_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v z : Fin m × Fin n}
    (hd : (pathGraph m ⊠ cycleGraph n).edist v z = 2) :
    1 ≤ ((fLabel a v : ℤ) - (fLabel a z : ℤ)).natAbs := by
  obtain ⟨i'', j'', hi'', hj'', hne, hz1, hz2⟩ :=
    pathProd_cycle_edist_eq_two_exists_shifts (two_le_of_pos_of_eleven_dvd hn_pos hn_dvd) hd
  obtain ⟨hlo, hhi⟩ := step1_dist2_diff_bounds ha hi'' hj'' hne
  exact linear_label_natAbs_sub_ge hn_dvd (coe_fLabel a v) (coe_fLabel a z)
    hz1 hz2 (by decide) hlo (by omega)

/-- For `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`, `fLabel a` is an $L(2, 1)$-labeling of the spanning
product `pathGraph m ⊠ cycleGraph n`. -/
theorem fLabel_isL21Labeling_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ cycleGraph n).IsL21Labeling (fLabel a) :=
  isL21Labeling_iff_edist.mpr
    ⟨fun _ _ hadj ↦ fLabel_adj_pathProd_cycle hn_pos hn_dvd ha hadj,
     fun _ _ hd ↦ fLabel_dist2_pathProd_cycle hn_pos hn_dvd ha hd⟩

/-- For `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`, `fLabel a` witnesses `HasL21Span 10` on
`pathGraph m ⊠ cycleGraph n`. -/
theorem fLabel_hasL21Span_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ cycleGraph n).HasL21Span 10 :=
  hasL21Span_iff_exists.mpr
    ⟨fLabel a, fLabel_isL21Labeling_pathProd_cycle hn_pos hn_dvd ha, fLabel_le_ten a⟩

/-- Adjacent vertices in `pathGraph m ⊠ cycleGraph n` receive `gLabel a` labels differing by at
least `2` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem gLabel_adj_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v w : Fin m × Fin n}
    (hadj : (pathGraph m ⊠ cycleGraph n).Adj v w) :
    2 ≤ ((gLabel a v : ℤ) - (gLabel a w : ℤ)).natAbs := by
  obtain ⟨i', j', hi', hj', hne, hw1, hw2⟩ :=
    pathProd_cycle_adj_exists_shifts (two_le_of_pos_of_eleven_dvd hn_pos hn_dvd) hadj
  obtain ⟨hlo, hhi⟩ := step1_adj_diff_g_bounds ha hi' hj' hne
  exact linear_label_natAbs_sub_ge hn_dvd (coe_gLabel a v) (coe_gLabel a w)
    hw1 hw2 (by decide) hlo (by omega)

/-- Vertices at extended distance `2` in `pathGraph m ⊠ cycleGraph n` receive `gLabel a` labels
differing by at least `1` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem gLabel_dist2_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v z : Fin m × Fin n}
    (hd : (pathGraph m ⊠ cycleGraph n).edist v z = 2) :
    1 ≤ ((gLabel a v : ℤ) - (gLabel a z : ℤ)).natAbs := by
  obtain ⟨i'', j'', hi'', hj'', hne, hz1, hz2⟩ :=
    pathProd_cycle_edist_eq_two_exists_shifts (two_le_of_pos_of_eleven_dvd hn_pos hn_dvd) hd
  obtain ⟨hlo, hhi⟩ := step1_dist2_diff_g_bounds ha hi'' hj'' hne
  exact linear_label_natAbs_sub_ge hn_dvd (coe_gLabel a v) (coe_gLabel a z)
    hz1 hz2 (by decide) hlo (by omega)

/-- For `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`, `gLabel a` is an $L(2, 1)$-labeling of the spanning
product `pathGraph m ⊠ cycleGraph n`. -/
theorem gLabel_isL21Labeling_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ cycleGraph n).IsL21Labeling (gLabel a) :=
  isL21Labeling_iff_edist.mpr
    ⟨fun _ _ hadj ↦ gLabel_adj_pathProd_cycle hn_pos hn_dvd ha hadj,
     fun _ _ hd ↦ gLabel_dist2_pathProd_cycle hn_pos hn_dvd ha hd⟩

/-- For `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`, `gLabel a` witnesses `HasL21Span 10` on
`pathGraph m ⊠ cycleGraph n`. -/
theorem gLabel_hasL21Span_pathProd_cycle {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ cycleGraph n).HasL21Span 10 :=
  hasL21Span_iff_exists.mpr
    ⟨gLabel a, gLabel_isL21Labeling_pathProd_cycle hn_pos hn_dvd ha, gLabel_le_ten a⟩

/-- Upper bound $\lambda(P_m \boxtimes C_n) \le 10$ whenever `0 < n` and `11 ∣ n`. -/
theorem pathProd_cycle_lambdaNumber_le_ten {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n) :
    (pathGraph m ⊠ cycleGraph n).lambdaNumber ≤ 10 :=
  lambdaNumber_le_of_isL21Labeling
    (fLabel_isL21Labeling_pathProd_cycle hn_pos hn_dvd (Or.inl rfl)) (fLabel_le_ten 1)

end PathProdCycle

/-! ### 3. Spanning Restriction to `pathGraph m ⊠ pathGraph n` -/

section PathProdPath

/-- `pathGraph m ⊠ pathGraph n` is a spanning subgraph of `pathGraph m ⊠ cycleGraph n`. -/
theorem pathGraph_strongProd_le_cycleGraph {m n : ℕ} :
    pathGraph m ⊠ pathGraph n ≤ pathGraph m ⊠ cycleGraph n := by
  intro x y hxy
  rw [strongProd_adj] at hxy ⊢
  exact ⟨hxy.1, hxy.2.1, hxy.2.2.imp id fun hadj ↦ pathGraph_le_cycleGraph hadj⟩

/-- `pathGraph m ⊠ pathGraph n` is a spanning subgraph of `cyclicCycleBundle m hm n ℓ` for all
`3 ≤ m`, `n : ℕ`, and `ℓ : ℤ`. -/
theorem pathProd_path_le_cyclicCycleBundle {m : ℕ} (hm : 3 ≤ m) {n : ℕ} (ℓ : ℤ) :
    pathGraph m ⊠ pathGraph n ≤ cyclicCycleBundle m hm n ℓ :=
  pathGraph_strongProd_le_cycleGraph.trans
    (pathGraph_strongProd_le_cyclicCycleBundle m hm n ℓ)

/-- Restricting `fLabel a` to the spanning subgraph `pathGraph m ⊠ pathGraph n` yields an
$L(2, 1)$-labeling whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem fLabel_isL21Labeling_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ pathGraph n).IsL21Labeling (fLabel a) :=
  (fLabel_isL21Labeling_pathProd_cycle hn_pos hn_dvd ha).of_le
    pathGraph_strongProd_le_cycleGraph

/-- Adjacent vertices in `pathGraph m ⊠ pathGraph n` receive `fLabel a` labels differing by at
least `2` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem fLabel_adj_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v w : Fin m × Fin n}
    (hadj : (pathGraph m ⊠ pathGraph n).Adj v w) :
    2 ≤ ((fLabel a v : ℤ) - (fLabel a w : ℤ)).natAbs :=
  (fLabel_isL21Labeling_pathProd_path hn_pos hn_dvd ha).adj hadj

/-- Vertices at extended distance `2` in `pathGraph m ⊠ pathGraph n` receive `fLabel a` labels
differing by at least `1` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem fLabel_dist2_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v z : Fin m × Fin n}
    (hd : (pathGraph m ⊠ pathGraph n).edist v z = 2) :
    1 ≤ ((fLabel a v : ℤ) - (fLabel a z : ℤ)).natAbs :=
  (fLabel_isL21Labeling_pathProd_path hn_pos hn_dvd ha).of_edist_eq_two hd

/-- For `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`, `fLabel a` witnesses `HasL21Span 10` on
`pathGraph m ⊠ pathGraph n`. -/
theorem fLabel_hasL21Span_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ pathGraph n).HasL21Span 10 :=
  hasL21Span_iff_exists.mpr
    ⟨fLabel a, fLabel_isL21Labeling_pathProd_path hn_pos hn_dvd ha, fLabel_le_ten a⟩

/-- Restricting `gLabel a` to the spanning subgraph `pathGraph m ⊠ pathGraph n` yields an
$L(2, 1)$-labeling whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem gLabel_isL21Labeling_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ pathGraph n).IsL21Labeling (gLabel a) :=
  (gLabel_isL21Labeling_pathProd_cycle hn_pos hn_dvd ha).of_le
    pathGraph_strongProd_le_cycleGraph

/-- Adjacent vertices in `pathGraph m ⊠ pathGraph n` receive `gLabel a` labels differing by at
least `2` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem gLabel_adj_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v w : Fin m × Fin n}
    (hadj : (pathGraph m ⊠ pathGraph n).Adj v w) :
    2 ≤ ((gLabel a v : ℤ) - (gLabel a w : ℤ)).natAbs :=
  (gLabel_isL21Labeling_pathProd_path hn_pos hn_dvd ha).adj hadj

/-- Vertices at extended distance `2` in `pathGraph m ⊠ pathGraph n` receive `gLabel a` labels
differing by at least `1` whenever `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`. -/
theorem gLabel_dist2_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) {v z : Fin m × Fin n}
    (hd : (pathGraph m ⊠ pathGraph n).edist v z = 2) :
    1 ≤ ((gLabel a v : ℤ) - (gLabel a z : ℤ)).natAbs :=
  (gLabel_isL21Labeling_pathProd_path hn_pos hn_dvd ha).of_edist_eq_two hd

/-- For `0 < n`, `11 ∣ n`, and `a ∈ {1, 2}`, `gLabel a` witnesses `HasL21Span 10` on
`pathGraph m ⊠ pathGraph n`. -/
theorem gLabel_hasL21Span_pathProd_path {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n)
    {a : ℕ} (ha : a = 1 ∨ a = 2) :
    (pathGraph m ⊠ pathGraph n).HasL21Span 10 :=
  hasL21Span_iff_exists.mpr
    ⟨gLabel a, gLabel_isL21Labeling_pathProd_path hn_pos hn_dvd ha, gLabel_le_ten a⟩

/-- Upper bound $\lambda(P_m \boxtimes P_n) \le 10$ whenever `0 < n` and `11 ∣ n`. -/
theorem pathProd_path_lambdaNumber_le_ten {m n : ℕ} (hn_pos : 0 < n) (hn_dvd : 11 ∣ n) :
    (pathGraph m ⊠ pathGraph n).lambdaNumber ≤ 10 :=
  lambdaNumber_le_of_isL21Labeling
    (fLabel_isL21Labeling_pathProd_path hn_pos hn_dvd (Or.inl rfl)) (fLabel_le_ten 1)

end PathProdPath

/-! ### 4. Concrete $P_{13} \boxtimes P_{11}$ and $P_{13} \boxtimes C_{11}$ Instances -/

section BenchmarkExample

/-- The periodic labeling `fLabel 1` (`2i + 5j mod 11`) is an $L(2, 1)$-labeling of
`pathGraph 13 ⊠ pathGraph 11`. -/
theorem path13_strongProd_path11_isL21Labeling_fOne :
    (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling (fLabel 1) :=
  fLabel_isL21Labeling_pathProd_path (by decide) (dvd_refl 11) (Or.inl rfl)

/-- The periodic labeling `fLabel 2` (`2i + 6j mod 11`) is an $L(2, 1)$-labeling of
`pathGraph 13 ⊠ pathGraph 11`. -/
theorem path13_strongProd_path11_isL21Labeling_fTwo :
    (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling (fLabel 2) :=
  fLabel_isL21Labeling_pathProd_path (by decide) (dvd_refl 11) (Or.inr rfl)

/-- The periodic labeling `gLabel 1` (`5i + 2j mod 11`) is an $L(2, 1)$-labeling of
`pathGraph 13 ⊠ pathGraph 11`. -/
theorem path13_strongProd_path11_isL21Labeling_gOne :
    (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling (gLabel 1) :=
  gLabel_isL21Labeling_pathProd_path (by decide) (dvd_refl 11) (Or.inl rfl)

/-- The periodic labeling `gLabel 2` (`6i + 2j mod 11`) is an $L(2, 1)$-labeling of
`pathGraph 13 ⊠ pathGraph 11`. -/
theorem path13_strongProd_path11_isL21Labeling_gTwo :
    (pathGraph 13 ⊠ pathGraph 11).IsL21Labeling (gLabel 2) :=
  gLabel_isL21Labeling_pathProd_path (by decide) (dvd_refl 11) (Or.inr rfl)

/-- Concrete upper bound $\lambda(P_{13} \boxtimes C_{11}) \le 10$. -/
theorem path13_strongProd_cycle11_lambdaNumber_le_ten :
    (pathGraph 13 ⊠ cycleGraph 11).lambdaNumber ≤ 10 :=
  pathProd_cycle_lambdaNumber_le_ten (by decide) (dvd_refl 11)

/-- Concrete upper bound $\lambda(P_{13} \boxtimes P_{11}) \le 10$. -/
theorem path13_strongProd_path11_lambdaNumber_le_ten :
    (pathGraph 13 ⊠ pathGraph 11).lambdaNumber ≤ 10 :=
  pathProd_path_lambdaNumber_le_ten (by decide) (dvd_refl 11)

end BenchmarkExample

end Papers.arxiv_2411_18992
