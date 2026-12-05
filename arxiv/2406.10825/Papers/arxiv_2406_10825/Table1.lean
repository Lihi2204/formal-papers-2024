module

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2406_10825.Engines

/-!
# Table 1 Optimal, Almost-Optimal, and Near-Optimal Codes for `arXiv:2406.10825`

Formalizes all 31 rows of Table 1 (`tab:A-q-5-3`) in Hao Chen, *Griesmer and Optimal Linear Codes
from the Affine Solomon-Stiffler Construction* (`main.tex`, lines
239–273), establishing both constructive `subspaceComplementCode` realizations with the prescribed
subspace dimensions and exact optimality classifications (`IsOptimalCodeParams`,
`IsAlmostOptimalCodeParams`, `IsNearOptimalCodeParams`), together with errata disproof/repairs and
concrete finite-field non-vacuity witnesses over `ZMod 3`, `GaloisField 2 2`, `ZMod 5`,
`GaloisField 2 3`, and `GaloisField 3 2`.

## Main declarations

* Subspace lifting and general realization/comparison helpers:
  `Papers.arxiv_2406_10825.exists_lift_pairwise_disjoint_subspaces`,
  `Papers.arxiv_2406_10825.exists_pairwise_disjoint_plane_and_lines_of_le`,
  `Papers.arxiv_2406_10825.realize_subspaceComplement_lines`,
  `Papers.arxiv_2406_10825.realize_subspaceComplement_of_sum_le`,
  `Papers.arxiv_2406_10825.realize_subspaceComplement_one_two_add`,
  `Papers.arxiv_2406_10825.hasLinearCodeParams_plane_and_lines_of_le`,
  `Papers.arxiv_2406_10825.hasLinearCodeParams_planes_and_lines_fin_four`,
  `Papers.arxiv_2406_10825.hasLinearCodeParams_subspace_sub_of_sum_le`.
* All 31 Table 1 row theorems: `Papers.arxiv_2406_10825.table1_row01` through
  `Papers.arxiv_2406_10825.table1_row31`.
* Errata disproof and concrete non-vacuity witnesses:
  `Papers.arxiv_2406_10825.table1_row28_not_optimal_of_card`,
  `Papers.arxiv_2406_10825.table1_row28_not_optimal`,
  `Papers.arxiv_2406_10825.table1_zmod3_witness`,
  `Papers.arxiv_2406_10825.table1_gf4_witness`,
  `Papers.arxiv_2406_10825.table1_zmod5_witness`,
  `Papers.arxiv_2406_10825.table1_gf8_witness`,
  `Papers.arxiv_2406_10825.table1_gf9_witness`.

## Source correspondence

* `main.tex` (`\label{tab:A-q-5-3}`, lines 239–273):
  * Rows 1–16 ($q = 3$, $k \in \{4, 5\}$):
    `Papers.arxiv_2406_10825.table1_row01`–`Papers.arxiv_2406_10825.table1_row16`.
  * Rows 17–27 ($q = 4$, $k \in \{3, 4\}$):
    `Papers.arxiv_2406_10825.table1_row17`–`Papers.arxiv_2406_10825.table1_row27`.
  * Rows 28–29 ($q = 5$, $k = 3$):
    `Papers.arxiv_2406_10825.table1_row28`–`Papers.arxiv_2406_10825.table1_row29`.
  * Rows 30–31 ($q \in \{8, 9\}$, $k = 2$):
    `Papers.arxiv_2406_10825.table1_row30`–`Papers.arxiv_2406_10825.table1_row31`.

## Formalization Notes

Three typographical/computational errors in Table 1 (`main.tex:251, 269, 270`) are documented and
resolved:
1. **Row 10 (`main.tex:251`)**: prints `[226, 5, 5, 150]_3` with a duplicated `5`; `(5, 2, 2)`
   yields the optimal `[226, 5, 150]_3` code (`Papers.arxiv_2406_10825.table1_row10`).
2. **Row 28 (`main.tex:269`)**: prints `q = 5, [96, 3, 72]_5, (3, 1, 2), optimal`. In fact
   `(3, 1, 2)` over `F_5` yields `n = 5^3 - 1 - (5 - 1) - (5^2 - 1) = 96` and
   `d = 4 * (5^2 - 5^0 - 5^1) = 76`, giving an optimal Griesmer `[96, 3, 76]_5` code
   (`Papers.arxiv_2406_10825.table1_row28`); consequently `[96, 3, 72]_5` is not optimal
   (`Papers.arxiv_2406_10825.table1_row28_not_optimal`).
3. **Row 29 (`main.tex:270`)**: prints `(3, 1, 2)` for `[116, 3, 92]_5`, whereas `(3, 1, 2)` has
   length `96`. The correct parameters are `(3, 1, 1)` (`n = 124 - 4 - 4 = 116`,
   `d = 4 * (25 - 1 - 1) = 92`), which is almost optimal via the `[116, 3, 93]_5` comparison
   code obtained by deleting one plane and two lines from `4 * χ_⊤` in `Fin 3 → F_5`
   (`Papers.arxiv_2406_10825.table1_row29`).
-/

public section

open Finset Function TauCeti CodingTheory

namespace Papers.arxiv_2406_10825

/-- Primality instance for `5`, enabling `Field (ZMod 5)`. -/
local instance instFactPrimeFiveTable1 : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ### Subspace lifting and general realization/comparison helpers -/

section Helpers

/-- Lift a family of pairwise disjoint subspaces of `Fin m → F` along the zero-padded coordinate
embedding into `Fin n → F` whenever `m ≤ n`, preserving pairwise disjointness and dimensions. -/
theorem exists_lift_pairwise_disjoint_subspaces {F : Type*} [Field F] {m n h : ℕ} (hm : m ≤ n)
    {S : Fin h → Submodule F (Fin m → F)}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j))) :
    ∃ S' : Fin h → Submodule F (Fin n → F),
      Pairwise (fun i j ↦ Disjoint (S' i) (S' j)) ∧
      ∀ i : Fin h, Module.finrank F (S' i) = Module.finrank F (S i) := by
  let ι : (Fin m → F) →ₗ[F] (Fin n → F) :=
    { toFun := fun x t ↦ if ht : t.1 < m then x ⟨t.1, ht⟩ else 0
      map_add' := fun x y ↦ funext fun t ↦ by by_cases ht : t.1 < m <;> simp [ht]
      map_smul' := fun c x ↦ funext fun t ↦ by by_cases ht : t.1 < m <;> simp [ht] }
  have hinj : Function.Injective ι := fun x y hxy ↦ funext fun t ↦ by
    have ht : t.1 < m := t.2
    simpa [ι, ht] using congrFun hxy ⟨t.1, by omega⟩
  refine ⟨fun i ↦ (S i).map ι, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · dsimp only
    rw [Submodule.disjoint_def]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
    have hxy : x = y := (hinj hyx).symm
    subst hxy
    simp [Submodule.disjoint_def.mp (hdisj hij) x hx hy]
  · exact ((S i).equivMapOfInjective ι hinj).finrank_eq.symm

/-- Constructive realization in `Fin k → F` (`3 ≤ k`) of one `2`-dimensional plane and
`r ≤ q ^ 2` `1`-dimensional lines, all mutually disjoint. -/
theorem exists_pairwise_disjoint_plane_and_lines_of_le {F : Type*} [Field F] [Fintype F]
    {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ Fintype.card F ^ 2) :
    ∃ S : Fin (r + 1) → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      Module.finrank F (S 0) = 2 ∧
      ∀ i : Fin r, Module.finrank F (S i.succ) = 1 := by
  obtain ⟨S, hdisj, h0, hsucc⟩ := exists_pairwise_disjoint_plane_and_lines hr
  obtain ⟨S', hdisj', hdim'⟩ := exists_lift_pairwise_disjoint_subspaces hk hdisj
  exact ⟨S', hdisj', (hdim' 0).trans h0, fun i ↦ (hdim' i.succ).trans (hsucc i)⟩

private lemma realize_subspaceComplement_of_disjoint {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q k h n d : ℕ} (hq : Fintype.card F = q) (hk : 1 ≤ k) (u : Fin h → ℕ)
    (hS : ∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i : Fin h, Module.finrank F (S i) = u i)
    (hu1 : ∀ i : Fin h, 1 ≤ u i)
    (hcond2 : ∑ i : Fin h, (q ^ u i - 1) < q ^ k - q ^ (k - 1))
    (hn : q ^ k - 1 - ∑ i : Fin h, (q ^ u i - 1) = n)
    (hd : (q - 1) * (q ^ (k - 1) - ∑ i : Fin h, q ^ (u i - 1)) = d) :
    (∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = u i) ∧
      Fintype.card (SubspaceComplementCoord S) = n ∧
      Module.finrank F (subspaceComplementCode S) = k ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → d ≤ hammingNorm c)) ∧
    HasLinearCodeParams F n k d := by
  obtain ⟨S, hdisj, hdim⟩ := hS
  have hdim1 : ∀ i : Fin h, 1 ≤ Module.finrank F (S i) := fun i ↦ (hdim i) ▸ hu1 i
  have hcond2' : ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) <
      Fintype.card F ^ k - Fintype.card F ^ (k - 1) := by
    simp_rw [hq, hdim]; exact hcond2
  obtain ⟨hc, hd0, hdist, _, hparams⟩ := subspaceComplementCode_params hk hdisj hdim1 hcond2'
  have hneq : Fintype.card F ^ k - 1 -
      ∑ i : Fin h, (Fintype.card F ^ Module.finrank F (S i) - 1) = n := by
    simp_rw [hq, hdim]; exact hn
  have hdeq : (Fintype.card F - 1) *
      (Fintype.card F ^ (k - 1) - ∑ i : Fin h, Fintype.card F ^ (Module.finrank F (S i) - 1)) =
      d := by
    simp_rw [hq, hdim]; exact hd
  rw [hneq] at hc hparams
  rw [hdeq] at hdist hparams
  exact ⟨⟨S, hdisj, hdim, hc, hd0, hdist⟩, hparams⟩

/-- General realization of an affine Solomon–Stiffler code deleting `h ≤ [k]_q` pairwise disjoint
lines via `exists_pairwise_disjoint_lines`. -/
theorem realize_subspaceComplement_lines {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q h : ℕ} (k n d : ℕ) (hq : Fintype.card F = q) (hk : 1 ≤ k)
    (hh : h ≤ qarySimplexLength q k) (hcond2 : h * (q - 1) < q ^ k - q ^ (k - 1))
    (hn : q ^ k - 1 - h * (q - 1) = n) (hd : (q - 1) * (q ^ (k - 1) - h) = d)
    (u : Fin h → ℕ) (hu : ∀ i : Fin h, u i = 1) :
    (∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = u i) ∧
      Fintype.card (SubspaceComplementCoord S) = n ∧
      Module.finrank F (subspaceComplementCode S) = k ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → d ≤ hammingNorm c)) ∧
    HasLinearCodeParams F n k d := by
  have hS : ∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i : Fin h, Module.finrank F (S i) = u i := by
    obtain ⟨S, hdisj, hdim⟩ := exists_pairwise_disjoint_lines (F := F) (hq ▸ hh)
    exact ⟨S, hdisj, fun i ↦ (hdim i).trans (hu i).symm⟩
  have hsum1 : ∑ i : Fin h, (q ^ u i - 1) = h * (q - 1) := by
    calc ∑ i : Fin h, (q ^ u i - 1) = ∑ _i : Fin h, (q - 1) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hu i, pow_one]
      _ = h * (q - 1) := by simp
  have hsum2 : ∑ i : Fin h, q ^ (u i - 1) = h := by
    calc ∑ i : Fin h, q ^ (u i - 1) = ∑ _i : Fin h, 1 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hu i]; simp
      _ = h := by simp
  exact realize_subspaceComplement_of_disjoint hq hk u hS (fun i ↦ by rw [hu i])
    (by simpa only [hsum1] using hcond2) (by simpa only [hsum1] using hn)
    (by simpa only [hsum2] using hd)

/-- General realization of an affine Solomon–Stiffler code from a direct-sum subspace family
(`∑ i, u i ≤ k`) via `exists_iSupIndep_subspaces`. -/
theorem realize_subspaceComplement_of_sum_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q h : ℕ} (k n d : ℕ) (hq : Fintype.card F = q) (hk : 1 ≤ k) (u : Fin h → ℕ)
    (hu1 : ∀ i : Fin h, 1 ≤ u i) (hsum : ∑ i : Fin h, u i ≤ k)
    (hcond2 : ∑ i : Fin h, (q ^ u i - 1) < q ^ k - q ^ (k - 1))
    (hn : q ^ k - 1 - ∑ i : Fin h, (q ^ u i - 1) = n)
    (hd : (q - 1) * (q ^ (k - 1) - ∑ i : Fin h, q ^ (u i - 1)) = d) :
    (∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin h, Module.finrank F (S i) = u i) ∧
      Fintype.card (SubspaceComplementCoord S) = n ∧
      Module.finrank F (subspaceComplementCode S) = k ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → d ≤ hammingNorm c)) ∧
    HasLinearCodeParams F n k d := by
  have hS : ∃ S : Fin h → Submodule F (Fin k → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧ ∀ i : Fin h, Module.finrank F (S i) = u i := by
    obtain ⟨S, hiSup, hdim⟩ := exists_iSupIndep_subspaces (F := F) hsum
    exact ⟨S, hiSup.pairwiseDisjoint, hdim⟩
  exact realize_subspaceComplement_of_disjoint hq hk u hS hu1 hcond2 hn hd

/-- General realization of an affine Solomon–Stiffler code of parameter tuple `(m + 2, 1, 2, m)`
via `exists_three_subspaces_disjoint_one_two`. -/
theorem realize_subspaceComplement_one_two_add {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q : ℕ} (m n d : ℕ) (hq : Fintype.card F = q) (hm : 1 ≤ m)
    (hcond2 : (q - 1) + (q ^ 2 - 1) + (q ^ m - 1) < q ^ (m + 2) - q ^ (m + 1))
    (hn : q ^ (m + 2) - 1 - ((q - 1) + (q ^ 2 - 1) + (q ^ m - 1)) = n)
    (hd : (q - 1) * (q ^ (m + 1) - (1 + q + q ^ (m - 1))) = d) :
    (∃ S : Fin 3 → Submodule F (Fin (m + 2) → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 2, m] i) ∧
      Fintype.card (SubspaceComplementCoord S) = n ∧
      Module.finrank F (subspaceComplementCode S) = m + 2 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → d ≤ hammingNorm c)) ∧
    HasLinearCodeParams F n (m + 2) d := by
  have hS : ∃ S : Fin 3 → Submodule F (Fin (m + 2) → F),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      ∀ i : Fin 3, Module.finrank F (S i) = ![1, 2, m] i := by
    obtain ⟨S, hdisj, h0, h1, h2⟩ := exists_three_subspaces_disjoint_one_two (F := F) hm
    refine ⟨S, hdisj, fun i ↦ ?_⟩
    fin_cases i <;> assumption
  have hu1 : ∀ i : Fin 3, 1 ≤ ![1, 2, m] i := fun i ↦ by fin_cases i <;> simp [hm]
  have hsum1 : ∑ i : Fin 3, (q ^ ![1, 2, m] i - 1) = (q - 1) + (q ^ 2 - 1) + (q ^ m - 1) := by
    rw [Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, add_assoc]
  have hsum2 : ∑ i : Fin 3, q ^ (![1, 2, m] i - 1) = 1 + q + q ^ (m - 1) := by
    rw [Fin.sum_univ_three]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, add_assoc]
  have hm2 : m + 2 - 1 = m + 1 := by omega
  exact realize_subspaceComplement_of_disjoint hq (by omega : 1 ≤ m + 2) ![1, 2, m] hS hu1
    (by rw [hsum1, hm2]; exact hcond2) (by rw [hsum1]; exact hn)
    (by rw [hsum2, hm2]; exact hd)

private lemma qarySimplexLength_two (q : ℕ) : qarySimplexLength q 2 = 1 + q := by
  rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

/-- Comparison code helper in `Fin k → F` (`3 ≤ k`) deleting one `2`-plane and `r ≤ q ^ 2`
disjoint lines from `e • χ_⊤` via `exists_pairwise_disjoint_plane_and_lines_of_le`. -/
theorem hasLinearCodeParams_plane_and_lines_of_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (k r e n d : ℕ) (hq : Fintype.card F = q) (hk : 3 ≤ k)
    (hr : r ≤ q ^ 2) (he : 1 ≤ e) (hpos : q + r < e * q ^ (k - 1))
    (hn : e * qarySimplexLength q k - (q + 1 + r) = n)
    (hd : e * q ^ (k - 1) - (q + r) = d) :
    HasLinearCodeParams F n k d := by
  obtain ⟨S, hdisj, h0, hsucc⟩ :=
    exists_pairwise_disjoint_plane_and_lines_of_le (F := F) hk (hq ▸ hr)
  have hdim : ∀ j : Fin (r + 1), 1 ≤ Module.finrank F (S j) :=
    Fin.cases (by omega) fun i ↦ by rw [hsucc i]
  have hlen : ∑ j : Fin (r + 1),
      (1 : ℕ) * qarySimplexLength (Fintype.card F) (Module.finrank F (S j)) = q + 1 + r := by
    rw [Fin.sum_univ_succ, one_mul, h0, hq, qarySimplexLength_two]
    have hrest : ∑ i : Fin r, 1 * qarySimplexLength q (Module.finrank F (S i.succ)) = r := by
      calc ∑ i : Fin r, 1 * qarySimplexLength q (Module.finrank F (S i.succ))
          = ∑ _i : Fin r, 1 := Finset.sum_congr rfl fun i _ ↦ by
              rw [hsucc i, qarySimplexLength_one, mul_one]
        _ = r := by simp
    omega
  have hwt : ∑ j : Fin (r + 1),
      (1 : ℕ) * Fintype.card F ^ (Module.finrank F (S j) - 1) = q + r := by
    rw [Fin.sum_univ_succ, one_mul, h0, hq]
    have hrest : ∑ i : Fin r, 1 * q ^ (Module.finrank F (S i.succ) - 1) = r := by
      calc ∑ i : Fin r, 1 * q ^ (Module.finrank F (S i.succ) - 1)
          = ∑ _i : Fin r, 1 := Finset.sum_congr rfl fun i _ ↦ by rw [hsucc i]; simp
        _ = r := by simp
    simp only [Nat.reduceSub, pow_one]; omega
  have hres := hasLinearCodeParams_projective_sub_disjoint (F := F) (by omega : 1 ≤ k) e hdisj
    (fun _ ↦ 1) (fun _ ↦ he) hdim (by rw [hwt, hq]; exact hpos)
  rw [hlen, hwt, hq] at hres
  simpa only [hn, hd] using hres

/-- Comparison code helper in `Fin 4 → F` deleting `r ≤ q` pairwise disjoint planes and `t ≤ 2`
disjoint lines in a complementary plane from `e • χ_⊤`. -/
theorem hasLinearCodeParams_planes_and_lines_fin_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q : ℕ} (r t e n d : ℕ) (hq : Fintype.card F = q) (hr : r ≤ q) (ht : t ≤ 2)
    (he : 1 ≤ e) (hpos : r * q + t < e * q ^ 3)
    (hn : e * qarySimplexLength q 4 - (r * (q + 1) + t) = n)
    (hd : e * q ^ 3 - (r * q + t) = d) :
    HasLinearCodeParams F n 4 d := by
  obtain ⟨S, hdisj, hplanes, hline0, hline1⟩ :=
    exists_pairwise_disjoint_planes_and_two_lines_fin_four (F := F) (hq ▸ hr)
  let c : Fin (r + 2) → ℕ := fun j ↦ if j.1 < r then 1 else if j.1 < r + t then 1 else 0
  have hce : ∀ j : Fin (r + 2), c j ≤ e := fun j ↦ by dsimp [c]; split_ifs <;> omega
  have hdim : ∀ j : Fin (r + 2), 1 ≤ Module.finrank F (S j) := fun j ↦ by
    have hjlt : j.1 < r + 2 := j.2
    by_cases hj : j.1 < r
    · have hj' : j = ⟨(⟨j.1, hj⟩ : Fin r).1, by omega⟩ := Fin.ext rfl
      rw [hj', hplanes ⟨j.1, hj⟩]; decide
    · by_cases hjr : j.1 = r
      · have hj' : j = ⟨r, by omega⟩ := Fin.ext hjr
        rw [hj', hline0]
      · have hj' : j = ⟨r + 1, by omega⟩ := Fin.ext (show j.1 = r + 1 by omega)
        rw [hj', hline1]
  have hc_tail : (if 0 < t then 1 else 0) + (if 1 < t then 1 else 0) = t := by
    interval_cases t <;> simp
  have hlen : ∑ j : Fin (r + 2),
      c j * qarySimplexLength (Fintype.card F) (Module.finrank F (S j)) = r * (q + 1) + t := by
    rw [Fin.sum_univ_add (a := r) (b := 2)]
    have hfst : ∑ i : Fin r, c (Fin.castAdd 2 i) *
          qarySimplexLength (Fintype.card F) (Module.finrank F (S (Fin.castAdd 2 i))) =
        r * (q + 1) := by
      calc ∑ i : Fin r, c (Fin.castAdd 2 i) *
              qarySimplexLength (Fintype.card F) (Module.finrank F (S (Fin.castAdd 2 i)))
          = ∑ _i : Fin r, (q + 1) := Finset.sum_congr rfl fun i _ ↦ by
              have hc1 : c (Fin.castAdd 2 i) = 1 := by simp [c, i.2]
              have hd2 : Module.finrank F (S (Fin.castAdd 2 i)) = 2 := by
                rw [show Fin.castAdd 2 i = ⟨i.1, by omega⟩ from Fin.ext rfl]
                exact hplanes i
              rw [hc1, one_mul, hd2, hq, qarySimplexLength_two, add_comm]
        _ = r * (q + 1) := by simp
    have hsnd : ∑ i : Fin 2, c (Fin.natAdd r i) *
          qarySimplexLength (Fintype.card F) (Module.finrank F (S (Fin.natAdd r i))) = t := by
      rw [Fin.sum_univ_two]
      have h0d : Module.finrank F (S (Fin.natAdd r 0)) = 1 := by simpa [Fin.natAdd] using hline0
      have h1d : Module.finrank F (S (Fin.natAdd r 1)) = 1 := by simpa [Fin.natAdd] using hline1
      have hc0 : c (Fin.natAdd r 0) = if 0 < t then 1 else 0 := by simp [c, Fin.natAdd]
      have hc1 : c (Fin.natAdd r 1) = if 1 < t then 1 else 0 := by simp [c, Fin.natAdd]
      rw [h0d, h1d, qarySimplexLength_one, mul_one, mul_one, hc0, hc1, hc_tail]
    rw [hfst, hsnd]
  have hwt : ∑ j : Fin (r + 2),
      c j * Fintype.card F ^ (Module.finrank F (S j) - 1) = r * q + t := by
    rw [Fin.sum_univ_add (a := r) (b := 2)]
    have hfst : ∑ i : Fin r,
        c (Fin.castAdd 2 i) * Fintype.card F ^ (Module.finrank F (S (Fin.castAdd 2 i)) - 1) =
        r * q := by
      calc ∑ i : Fin r, c (Fin.castAdd 2 i) *
              Fintype.card F ^ (Module.finrank F (S (Fin.castAdd 2 i)) - 1)
          = ∑ _i : Fin r, q := Finset.sum_congr rfl fun i _ ↦ by
              have hc1 : c (Fin.castAdd 2 i) = 1 := by simp [c, i.2]
              have hd2 : Module.finrank F (S (Fin.castAdd 2 i)) = 2 := by
                rw [show Fin.castAdd 2 i = ⟨i.1, by omega⟩ from Fin.ext rfl]
                exact hplanes i
              rw [hc1, one_mul, hd2, hq]; simp
        _ = r * q := by simp
    have hsnd : ∑ i : Fin 2,
        c (Fin.natAdd r i) * Fintype.card F ^ (Module.finrank F (S (Fin.natAdd r i)) - 1) = t := by
      rw [Fin.sum_univ_two]
      have h0d : Module.finrank F (S (Fin.natAdd r 0)) = 1 := by simpa [Fin.natAdd] using hline0
      have h1d : Module.finrank F (S (Fin.natAdd r 1)) = 1 := by simpa [Fin.natAdd] using hline1
      have hc0 : c (Fin.natAdd r 0) = if 0 < t then 1 else 0 := by simp [c, Fin.natAdd]
      have hc1 : c (Fin.natAdd r 1) = if 1 < t then 1 else 0 := by simp [c, Fin.natAdd]
      rw [h0d, h1d]
      simp only [Nat.sub_self, pow_zero, mul_one, hc0, hc1, hc_tail]
    rw [hfst, hsnd]
  have hres := hasLinearCodeParams_projective_sub_disjoint (F := F) (by decide : 1 ≤ 4) e hdisj
    c hce hdim (by rw [hwt, hq]; exact hpos)
  rw [hlen, hwt, hq] at hres
  simpa only [hn, hd] using hres

/-- Comparison code helper in `Fin k → F` deleting a direct-sum family (`∑ i, u i ≤ k`) from
`e • χ_⊤` via `exists_iSupIndep_subspaces`. -/
theorem hasLinearCodeParams_subspace_sub_of_sum_le {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {q h : ℕ} (k e n d : ℕ) (hq : Fintype.card F = q) (hk : 1 ≤ k) (he : 1 ≤ e)
    (u : Fin h → ℕ) (hu1 : ∀ i : Fin h, 1 ≤ u i) (hsum : ∑ i : Fin h, u i ≤ k)
    (hpos : ∑ i : Fin h, q ^ (u i - 1) < e * q ^ (k - 1))
    (hn : e * qarySimplexLength q k - ∑ i : Fin h, qarySimplexLength q (u i) = n)
    (hd : e * q ^ (k - 1) - ∑ i : Fin h, q ^ (u i - 1) = d) :
    HasLinearCodeParams F n k d := by
  obtain ⟨S, hiSup, hdim⟩ := exists_iSupIndep_subspaces (F := F) hsum
  have hdim1 : ∀ i : Fin h, 1 ≤ Module.finrank F (S i) := fun i ↦ (hdim i) ▸ hu1 i
  have hpos' : ∑ i : Fin h, (1 : ℕ) * Fintype.card F ^ (Module.finrank F (S i) - 1) <
      e * Fintype.card F ^ (k - 1) := by
    simp_rw [one_mul, hdim, hq]; exact hpos
  have hres := hasLinearCodeParams_projective_sub_disjoint hk e hiSup.pairwiseDisjoint
    (fun _ ↦ 1) (fun _ ↦ he) hdim1 hpos'
  simp_rw [one_mul, hdim, hq] at hres
  simpa only [hn, hd] using hres

private lemma not_params_two {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q n d : ℕ} (hq : Fintype.card F = q) (h : n < d + (d + q - 1) / q) :
    ¬ HasLinearCodeParams F n 2 d := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by decide) ?_
  rw [hq, griesmerBound_def, Finset.sum_range_succ, Finset.sum_range_one]; simpa using h

private lemma not_params_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q n d : ℕ} (hq : Fintype.card F = q)
    (h : n < d + (d + q - 1) / q + (d + q ^ 2 - 1) / q ^ 2) :
    ¬ HasLinearCodeParams F n 3 d := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by decide) ?_
  rw [hq, griesmerBound_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simpa [add_assoc] using h

private lemma not_params_four {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q n d : ℕ} (hq : Fintype.card F = q)
    (h : n < d + (d + q - 1) / q + (d + q ^ 2 - 1) / q ^ 2 + (d + q ^ 3 - 1) / q ^ 3) :
    ¬ HasLinearCodeParams F n 4 d := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by decide) ?_
  rw [hq, griesmerBound_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simpa [add_assoc] using h

private lemma not_params_five {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {q n d : ℕ} (hq : Fintype.card F = q)
    (h : n < d + (d + q - 1) / q + (d + q ^ 2 - 1) / q ^ 2 + (d + q ^ 3 - 1) / q ^ 3 +
      (d + q ^ 4 - 1) / q ^ 4) :
    ¬ HasLinearCodeParams F n 5 d := by
  refine not_hasLinearCodeParams_of_lt_griesmerBound (by decide) ?_
  rw [hq, griesmerBound_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simpa [add_assoc] using h

private lemma qarySimplexLength_three {q : ℕ} : qarySimplexLength q 3 = 1 + q + q ^ 2 := by
  rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one]

private lemma qarySimplexLength_four {q : ℕ} :
    qarySimplexLength q 4 = 1 + q + q ^ 2 + q ^ 3 := by
  rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, pow_zero, pow_one]

private lemma qarySimplexLength_five {q : ℕ} :
    qarySimplexLength q 5 = 1 + q + q ^ 2 + q ^ 3 + q ^ 4 := by
  rw [qarySimplexLength_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]

end Helpers

/-! ### Table 1 rows (`q = 3`) -/

section Table1Q3

/-- Table 1, Row 1 (`main.tex:242`): optimal `[52, 4, 34]_3` code from `(4, 1, 3)`. -/
theorem table1_row01 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 3] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 52 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 34 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 52 4 34 := by
  have h := realize_subspaceComplement_of_sum_le 4 52 34 hq (by decide) ![1, 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

/-- Table 1, Row 2 (`main.tex:243`): optimal `[64, 4, 42]_3` code from `(4, 2, 2)`. -/
theorem table1_row02 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![2, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 64 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 42 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 64 4 42 := by
  have h := realize_subspaceComplement_of_sum_le 4 64 42 hq (by decide) ![2, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

/-- Table 1, Row 3 (`main.tex:244`): almost optimal `[68, 4, 44]_3` code from `(4, 1, 1, 2)`
(comparison `[68, 4, ≥ 45]_3` from `3` disjoint planes in `Fin 4 → F`). -/
theorem table1_row03 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 3 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 1, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 68 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 44 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 68 4 44 := by
  have h := realize_subspaceComplement_of_sum_le 4 68 44 hq (by decide) ![1, 1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have hcmp := hasLinearCodeParams_planes_and_lines_fin_four 3 0 2 68 45 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_four hq (by decide)⟩

/-- Table 1, Row 4 (`main.tex:245`): optimal `[70, 4, 46]_3` code from `(4, 1, 2)`. -/
theorem table1_row04 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 70 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 46 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 70 4 46 := by
  have h := realize_subspaceComplement_of_sum_le 4 70 46 hq (by decide) ![1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

/-- Table 1, Row 5 (`main.tex:246`): almost optimal `[74, 4, 48]_3` code from `(4, 1, 1, 1)`
(comparison `[74, 4, ≥ 49]_3` from `1` plane and `2` lines in `Fin 4 → F`). -/
theorem table1_row05 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 3 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 74 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 48 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 74 4 48 := by
  have h := realize_subspaceComplement_lines 4 74 48 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1] (by decide)
  have hcmp := hasLinearCodeParams_planes_and_lines_fin_four 1 2 2 74 49 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_four hq (by decide)⟩

/-- Table 1, Row 6 (`main.tex:247`): optimal `[78, 4, 52]_3` code from `(4, 1)`. -/
theorem table1_row06 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 1 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 1, Module.finrank F (S i) = ![1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 78 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 52 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 78 4 52 := by
  have h := realize_subspaceComplement_lines 4 78 52 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by decide) (by decide) ![1] (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

/-- Table 1, Row 7 (`main.tex:248`): optimal `[206, 5, 136]_3` code from `(5, 1, 2, 3)`. -/
theorem table1_row07 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 3 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 2, 3] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 206 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 136 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 206 5 136 := by
  have h := realize_subspaceComplement_one_two_add 3 206 136 hq (by decide)
    (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_five hq (by decide)⟩

/-- Table 1, Row 8 (`main.tex:249`): optimal `[208, 5, 138]_3` code from `(5, 2, 3)`. -/
theorem table1_row08 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![2, 3] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 208 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 138 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 208 5 138 := by
  have h := realize_subspaceComplement_of_sum_le 5 208 138 hq (by decide) ![2, 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_five hq (by decide)⟩

/-- Table 1, Row 9 (`main.tex:250`): optimal `[214, 5, 142]_3` code from `(5, 1, 3)`. -/
theorem table1_row09 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 3] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 214 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 142 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 214 5 142 := by
  have h := realize_subspaceComplement_of_sum_le 5 214 142 hq (by decide) ![1, 3]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_five hq (by decide)⟩

/-- Table 1, Row 10 (`main.tex:251`, typo `[226, 5, 5, 150]_3` repaired to `[226, 5, 150]_3`):
optimal `[226, 5, 150]_3` code from `(5, 2, 2)`. -/
theorem table1_row10 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![2, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 226 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 150 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 226 5 150 := by
  have h := realize_subspaceComplement_of_sum_le 5 226 150 hq (by decide) ![2, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_five hq (by decide)⟩

/-- Table 1, Row 11 (`main.tex:252`): optimal `[232, 5, 154]_3` code from `(5, 1, 2)`. -/
theorem table1_row11 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 232 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 154 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 232 5 154 := by
  have h := realize_subspaceComplement_of_sum_le 5 232 154 hq (by decide) ![1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_five hq (by decide)⟩

/-- Table 1, Row 12 (`main.tex:253`): near optimal `[232, 5, 152]_3` code from `(5, 1, 1, 1, 1, 1)`
(comparison `[232, 5, ≥ 154]_3` from Row 11). -/
theorem table1_row12 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 5 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 5, Module.finrank F (S i) = ![1, 1, 1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 232 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 152 ≤ hammingNorm c)) ∧
    IsNearOptimalCodeParams F 232 5 152 := by
  have h := realize_subspaceComplement_lines 5 232 152 hq (by decide)
    (by rw [qarySimplexLength_five]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1, 1, 1] (by decide)
  exact ⟨h.1, h.2, (table1_row11 hq).2.hasLinearCodeParams, not_params_five hq (by decide)⟩

/-- Table 1, Row 13 (`main.tex:254`): near optimal `[234, 5, 154]_3` code from `(5, 1, 1, 1, 1)`
(comparison `[234, 5, ≥ 156]_3` via `exists_iSupIndep_subspaces` with `u = (2, 2)`). -/
theorem table1_row13 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 4 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 4, Module.finrank F (S i) = ![1, 1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 234 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 154 ≤ hammingNorm c)) ∧
    IsNearOptimalCodeParams F 234 5 154 := by
  have h := realize_subspaceComplement_lines 5 234 154 hq (by decide)
    (by rw [qarySimplexLength_five]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1, 1] (by decide)
  have hcmp := hasLinearCodeParams_subspace_sub_of_sum_le 5 2 234 156 hq
    (by decide) (by decide) ![2, 2] (by decide) (by decide) (by decide)
    (by
      rw [qarySimplexLength_five, Fin.sum_univ_two, show ![2, 2] 0 = 2 from rfl,
        show ![2, 2] 1 = 2 from rfl, qarySimplexLength_two]
      decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_five hq (by decide)⟩

/-- Table 1, Row 14 (`main.tex:255`): almost optimal `[236, 5, 156]_3` code from `(5, 1, 1, 1)`
(comparison `[236, 5, ≥ 157]_3` via `exists_iSupIndep_subspaces` with `u = (2, 1, 1)`). -/
theorem table1_row14 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 3 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 236 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 156 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 236 5 156 := by
  have h := realize_subspaceComplement_lines 5 236 156 hq (by decide)
    (by rw [qarySimplexLength_five]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1] (by decide)
  have hcmp := hasLinearCodeParams_subspace_sub_of_sum_le 5 2 236 157 hq
    (by decide) (by decide) ![2, 1, 1] (by decide) (by decide) (by decide)
    (by
      rw [qarySimplexLength_five, Fin.sum_univ_three, show ![2, 1, 1] 0 = 2 from rfl,
        show ![2, 1, 1] 1 = 1 from rfl, show ![2, 1, 1] 2 = 1 from rfl, qarySimplexLength_two,
        qarySimplexLength_one]
      decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_five hq (by decide)⟩

/-- Table 1, Row 15 (`main.tex:256`): almost optimal `[238, 5, 158]_3` code from `(5, 1, 1)`
(comparison `[238, 5, ≥ 159]_3` via `exists_iSupIndep_subspaces` with `u = (2,)`). -/
theorem table1_row15 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 2 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 238 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 158 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 238 5 158 := by
  have h := realize_subspaceComplement_lines 5 238 158 hq (by decide)
    (by rw [qarySimplexLength_five]; decide) (by decide) (by decide) (by decide)
    ![1, 1] (by decide)
  have hcmp := hasLinearCodeParams_subspace_sub_of_sum_le 5 2 238 159 hq
    (by decide) (by decide) ![2] (by decide) (by decide) (by decide)
    (by
      rw [qarySimplexLength_five, Fin.sum_univ_one, Matrix.cons_val_zero, qarySimplexLength_two]
      decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_five hq (by decide)⟩

/-- Table 1, Row 16 (`main.tex:257`): optimal `[240, 5, 160]_3` code from `(5, 1)`. -/
theorem table1_row16 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 3) :
    (∃ S : Fin 1 → Submodule F (Fin 5 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 1, Module.finrank F (S i) = ![1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 240 ∧
      Module.finrank F (subspaceComplementCode S) = 5 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 160 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 240 5 160 := by
  have h := realize_subspaceComplement_lines 5 240 160 hq (by decide)
    (by rw [qarySimplexLength_five]; decide) (by decide) (by decide) (by decide) ![1] (by decide)
  exact ⟨h.1, h.2, not_params_five hq (by decide)⟩

end Table1Q3

/-! ### Table 1 rows (`q = 4`) -/

section Table1Q4

/-- Table 1, Row 17 (`main.tex:258`): optimal `[45, 3, 33]_4` code from `(3, 1, 2)`. -/
theorem table1_row17 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 2 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 45 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 33 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 45 3 33 := by
  have h := realize_subspaceComplement_of_sum_le 3 45 33 hq (by decide) ![1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_three hq (by decide)⟩

/-- Table 1, Row 18 (`main.tex:259`): optimal `[48, 3, 36]_4` code from `(3, 2)`. -/
theorem table1_row18 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 1 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 1, Module.finrank F (S i) = ![2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 48 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 36 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 48 3 36 := by
  have h := realize_subspaceComplement_of_sum_le 3 48 36 hq (by decide) ![2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_three hq (by decide)⟩

/-- Table 1, Row 19 (`main.tex:260`): almost optimal `[54, 3, 39]_4` code from `(3, 1, 1, 1)`
(comparison `[54, 3, ≥ 40]_4` from `1` plane and `4` lines in `Fin 3 → F`). -/
theorem table1_row19 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 3 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 54 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 39 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 54 3 39 := by
  have h := realize_subspaceComplement_lines 3 54 39 hq (by decide)
    (by rw [qarySimplexLength_three]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1] (by decide)
  have hcmp := hasLinearCodeParams_plane_and_lines_of_le 3 4 3 54 40 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_three]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_three hq (by decide)⟩

/-- Table 1, Row 20 (`main.tex:261`): almost optimal `[57, 3, 42]_4` code from `(3, 1, 1)`
(comparison `[57, 3, ≥ 43]_4` from `1` plane and `1` line in `Fin 3 → F`). -/
theorem table1_row20 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 2 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 57 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 42 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 57 3 42 := by
  have h := realize_subspaceComplement_lines 3 57 42 hq (by decide)
    (by rw [qarySimplexLength_three]; decide) (by decide) (by decide) (by decide)
    ![1, 1] (by decide)
  have hcmp := hasLinearCodeParams_plane_and_lines_of_le 3 1 3 57 43 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_three]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_three hq (by decide)⟩

/-- Table 1, Row 21 (`main.tex:262`): optimal `[60, 3, 45]_4` code from `(3, 1)`. -/
theorem table1_row21 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 1 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 1, Module.finrank F (S i) = ![1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 60 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 45 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 60 3 45 := by
  have h := realize_subspaceComplement_lines 3 60 45 hq (by decide)
    (by rw [qarySimplexLength_three]; decide) (by decide) (by decide) (by decide) ![1] (by decide)
  exact ⟨h.1, h.2, not_params_three hq (by decide)⟩

/-- Table 1, Row 22 (`main.tex:263`): optimal `[225, 4, 168]_4` code from `(4, 2, 2)`. -/
theorem table1_row22 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![2, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 225 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 168 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 225 4 168 := by
  have h := realize_subspaceComplement_of_sum_le 4 225 168 hq (by decide) ![2, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

/-- Table 1, Row 23 (`main.tex:264`): optimal `[237, 4, 177]_4` code from `(4, 1, 2)`. -/
theorem table1_row23 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 237 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 177 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 237 4 177 := by
  have h := realize_subspaceComplement_of_sum_le 4 237 177 hq (by decide) ![1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

/-- Table 1, Row 24 (`main.tex:265`): near optimal `[243, 4, 180]_4` code from `(4, 1, 1, 1, 1)`
(comparison `[243, 4, ≥ 182]_4` from `2` planes and `2` lines in `Fin 4 → F`). -/
theorem table1_row24 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 4 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 4, Module.finrank F (S i) = ![1, 1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 243 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 180 ≤ hammingNorm c)) ∧
    IsNearOptimalCodeParams F 243 4 180 := by
  have h := realize_subspaceComplement_lines 4 243 180 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1, 1] (by decide)
  have hcmp := hasLinearCodeParams_planes_and_lines_fin_four 2 2 3 243 182 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_four hq (by decide)⟩

/-- Table 1, Row 25 (`main.tex:266`): almost optimal `[246, 4, 183]_4` code from `(4, 1, 1, 1)`
(comparison `[246, 4, ≥ 184]_4` from lifting `1` plane and `4` lines into `Fin 4 → F`). -/
theorem table1_row25 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 3 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 3, Module.finrank F (S i) = ![1, 1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 246 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 183 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 246 4 183 := by
  have h := realize_subspaceComplement_lines 4 246 183 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by decide) (by decide)
    ![1, 1, 1] (by decide)
  have hcmp := hasLinearCodeParams_plane_and_lines_of_le 4 4 3 246 184 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_four hq (by decide)⟩

/-- Table 1, Row 26 (`main.tex:267`): almost optimal `[249, 4, 186]_4` code from `(4, 1, 1)`
(comparison `[249, 4, ≥ 187]_4` from lifting `1` plane and `1` line into `Fin 4 → F`). -/
theorem table1_row26 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 2 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 249 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 186 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 249 4 186 := by
  have h := realize_subspaceComplement_lines 4 249 186 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by decide) (by decide)
    ![1, 1] (by decide)
  have hcmp := hasLinearCodeParams_plane_and_lines_of_le 4 1 3 249 187 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_four]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_four hq (by decide)⟩

/-- Table 1, Row 27 (`main.tex:268`): optimal `[252, 4, 189]_4` code from `(4, 1)`. -/
theorem table1_row27 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 4) :
    (∃ S : Fin 1 → Submodule F (Fin 4 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 1, Module.finrank F (S i) = ![1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 252 ∧
      Module.finrank F (subspaceComplementCode S) = 4 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 189 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 252 4 189 := by
  have h := realize_subspaceComplement_lines 4 252 189 hq (by decide)
    (by rw [qarySimplexLength_four]; decide) (by decide) (by decide) (by decide) ![1] (by decide)
  exact ⟨h.1, h.2, not_params_four hq (by decide)⟩

end Table1Q4

/-! ### Table 1 rows (`q = 5, 8, 9`) and Row 28 erratum disproof -/

section Table1Q589

/-- Table 1, Row 28 (repaired, `main.tex:269`, where `[96, 3, 72]_5` is a typo for
`[96, 3, 76]_5`): optimal `[96, 3, 76]_5` code from `(3, 1, 2)`. -/
theorem table1_row28 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 5) :
    (∃ S : Fin 2 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 2] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 96 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 76 ≤ hammingNorm c)) ∧
    IsOptimalCodeParams F 96 3 76 := by
  have h := realize_subspaceComplement_of_sum_le 3 96 76 hq (by decide) ![1, 2]
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨h.1, h.2, not_params_three hq (by decide)⟩

/-- General Row 28 disproof: over any field `F` of cardinality `5`, `[96, 3, 72]_5` is not
optimal because `(3, 1, 2)` produces a `[96, 3, ≥ 76]_5` code. -/
theorem table1_row28_not_optimal_of_card {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F = 5) : ¬ IsOptimalCodeParams F 96 3 72 := fun hopt ↦
  hopt.2 ((table1_row28 hq).2.hasLinearCodeParams.mono_dist (by decide))

/-- Table 1, Row 28 disproof over `ZMod 5` (`main.tex:269`): `[96, 3, 72]_5` is not optimal. -/
theorem table1_row28_not_optimal : ¬ IsOptimalCodeParams (ZMod 5) 96 3 72 :=
  table1_row28_not_optimal_of_card (ZMod.card 5)

/-- Table 1, Row 29 (repaired, `main.tex:270`, where `(3, 1, 2)` is a typo for `(3, 1, 1)`):
almost optimal `[116, 3, 92]_5` code from `(3, 1, 1)` (comparison `[116, 3, ≥ 93]_5` from `1` plane
and `2` lines in `Fin 3 → F`). -/
theorem table1_row29 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 5) :
    (∃ S : Fin 2 → Submodule F (Fin 3 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 116 ∧
      Module.finrank F (subspaceComplementCode S) = 3 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 92 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 116 3 92 := by
  have h := realize_subspaceComplement_lines 3 116 92 hq (by decide)
    (by rw [qarySimplexLength_three]; decide) (by decide) (by decide) (by decide)
    ![1, 1] (by decide)
  have hcmp := hasLinearCodeParams_plane_and_lines_of_le 3 2 4 116 93 hq
    (by decide) (by decide) (by decide) (by decide) (by rw [qarySimplexLength_three]; decide)
    (by decide)
  exact ⟨h.1, h.2, hcmp, not_params_three hq (by decide)⟩

/-- Table 1, Row 30 (`main.tex:271`): almost optimal `[49, 2, 42]_8` code from `(2, 1, 1)`
(comparison `[49, 2, ≥ 43]_8` via `hasLinearCodeParams_fin_two_of_le`). -/
theorem table1_row30 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 8) :
    (∃ S : Fin 2 → Submodule F (Fin 2 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 49 ∧
      Module.finrank F (subspaceComplementCode S) = 2 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 42 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 49 2 42 := by
  have h := realize_subspaceComplement_lines 2 49 42 hq (by decide)
    (by rw [qarySimplexLength_two]; decide) (by decide) (by decide) (by decide) ![1, 1] (by decide)
  have hcmp := hasLinearCodeParams_fin_two_of_le (F := F) (n := 49) (d := 43)
    (by decide) (by decide) (by rw [hq]; decide)
  exact ⟨h.1, h.2, hcmp, not_params_two hq (by decide)⟩

/-- Table 1, Row 31 (`main.tex:272`): almost optimal `[64, 2, 56]_9` code from `(2, 1, 1)`
(comparison `[64, 2, ≥ 57]_9` via `hasLinearCodeParams_fin_two_of_le`). -/
theorem table1_row31 {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F = 9) :
    (∃ S : Fin 2 → Submodule F (Fin 2 → F), Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
      (∀ i : Fin 2, Module.finrank F (S i) = ![1, 1] i) ∧
      Fintype.card (SubspaceComplementCoord S) = 64 ∧
      Module.finrank F (subspaceComplementCode S) = 2 ∧
      (∀ c ∈ subspaceComplementCode S, c ≠ 0 → 56 ≤ hammingNorm c)) ∧
    IsAlmostOptimalCodeParams F 64 2 56 := by
  have h := realize_subspaceComplement_lines 2 64 56 hq (by decide)
    (by rw [qarySimplexLength_two]; decide) (by decide) (by decide) (by decide) ![1, 1] (by decide)
  have hcmp := hasLinearCodeParams_fin_two_of_le (F := F) (n := 64) (d := 57)
    (by decide) (by decide) (by rw [hq]; decide)
  exact ⟨h.1, h.2, hcmp, not_params_two hq (by decide)⟩

end Table1Q589

/-! ### Concrete finite-field non-vacuity witnesses (`q = 3, 4, 5, 8, 9`) -/

section NonVacuityWitnesses

/-- Concrete `q = 3` non-vacuity witness instantiating Rows 1–16 of Table 1 over `ZMod 3`. -/
theorem table1_zmod3_witness :
    IsOptimalCodeParams (ZMod 3) 52 4 34 ∧
    IsOptimalCodeParams (ZMod 3) 64 4 42 ∧
    IsAlmostOptimalCodeParams (ZMod 3) 68 4 44 ∧
    IsOptimalCodeParams (ZMod 3) 70 4 46 ∧
    IsAlmostOptimalCodeParams (ZMod 3) 74 4 48 ∧
    IsOptimalCodeParams (ZMod 3) 78 4 52 ∧
    IsOptimalCodeParams (ZMod 3) 206 5 136 ∧
    IsOptimalCodeParams (ZMod 3) 208 5 138 ∧
    IsOptimalCodeParams (ZMod 3) 214 5 142 ∧
    IsOptimalCodeParams (ZMod 3) 226 5 150 ∧
    IsOptimalCodeParams (ZMod 3) 232 5 154 ∧
    IsNearOptimalCodeParams (ZMod 3) 232 5 152 ∧
    IsNearOptimalCodeParams (ZMod 3) 234 5 154 ∧
    IsAlmostOptimalCodeParams (ZMod 3) 236 5 156 ∧
    IsAlmostOptimalCodeParams (ZMod 3) 238 5 158 ∧
    IsOptimalCodeParams (ZMod 3) 240 5 160 := by
  have hq : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  exact ⟨(table1_row01 hq).2, (table1_row02 hq).2, (table1_row03 hq).2, (table1_row04 hq).2,
    (table1_row05 hq).2, (table1_row06 hq).2, (table1_row07 hq).2, (table1_row08 hq).2,
    (table1_row09 hq).2, (table1_row10 hq).2, (table1_row11 hq).2, (table1_row12 hq).2,
    (table1_row13 hq).2, (table1_row14 hq).2, (table1_row15 hq).2, (table1_row16 hq).2⟩

/-- Concrete `q = 4` non-vacuity witness instantiating Rows 17–27 of Table 1 over
`GaloisField 2 2`. -/
theorem table1_gf4_witness :
    ∃ _dec : DecidableEq (GaloisField 2 2),
      IsOptimalCodeParams (GaloisField 2 2) 45 3 33 ∧
      IsOptimalCodeParams (GaloisField 2 2) 48 3 36 ∧
      IsAlmostOptimalCodeParams (GaloisField 2 2) 54 3 39 ∧
      IsAlmostOptimalCodeParams (GaloisField 2 2) 57 3 42 ∧
      IsOptimalCodeParams (GaloisField 2 2) 60 3 45 ∧
      IsOptimalCodeParams (GaloisField 2 2) 225 4 168 ∧
      IsOptimalCodeParams (GaloisField 2 2) 237 4 177 ∧
      IsNearOptimalCodeParams (GaloisField 2 2) 243 4 180 ∧
      IsAlmostOptimalCodeParams (GaloisField 2 2) 246 4 183 ∧
      IsAlmostOptimalCodeParams (GaloisField 2 2) 249 4 186 ∧
      IsOptimalCodeParams (GaloisField 2 2) 252 4 189 := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 2 2) = 4 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]; decide
  exact ⟨inferInstance, (table1_row17 hq).2, (table1_row18 hq).2, (table1_row19 hq).2,
    (table1_row20 hq).2, (table1_row21 hq).2, (table1_row22 hq).2, (table1_row23 hq).2,
    (table1_row24 hq).2, (table1_row25 hq).2, (table1_row26 hq).2, (table1_row27 hq).2⟩

/-- Concrete `q = 5` non-vacuity witness instantiating Rows 28–29 (repaired) and the Row 28
disproof over `ZMod 5`. -/
theorem table1_zmod5_witness :
    IsOptimalCodeParams (ZMod 5) 96 3 76 ∧
    ¬ IsOptimalCodeParams (ZMod 5) 96 3 72 ∧
    IsAlmostOptimalCodeParams (ZMod 5) 116 3 92 := by
  have hq : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  exact ⟨(table1_row28 hq).2, table1_row28_not_optimal, (table1_row29 hq).2⟩

/-- Concrete `q = 8` non-vacuity witness instantiating Row 30 of Table 1 over
`GaloisField 2 3`. -/
theorem table1_gf8_witness :
    ∃ _dec : DecidableEq (GaloisField 2 3),
      IsAlmostOptimalCodeParams (GaloisField 2 3) 49 2 42 := by
  classical
  let _ : Fintype (GaloisField 2 3) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 2 3) = 8 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 3 (by decide)]; decide
  exact ⟨inferInstance, (table1_row30 hq).2⟩

/-- Concrete `q = 9` non-vacuity witness instantiating Row 31 of Table 1 over
`GaloisField 3 2`. -/
theorem table1_gf9_witness :
    ∃ _dec : DecidableEq (GaloisField 3 2),
      IsAlmostOptimalCodeParams (GaloisField 3 2) 64 2 56 := by
  classical
  let _ : Fintype (GaloisField 3 2) := Fintype.ofFinite _
  have hq : Fintype.card (GaloisField 3 2) = 9 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 3 2 (by decide)]; decide
  exact ⟨inferInstance, (table1_row31 hq).2⟩

end NonVacuityWitnesses

end Papers.arxiv_2406_10825
