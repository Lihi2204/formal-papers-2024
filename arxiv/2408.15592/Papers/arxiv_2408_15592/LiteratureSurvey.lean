module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Xu, Haibin Kan, Guangyue Han,
   "$r$-Minimal Codes with Respect to Rank Metric", arXiv:2408.15592 (v1),
   https://arxiv.org/abs/2408.15592, DOI:
   https://doi.org/10.1109/tit.2025.3585604. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.LinearSet.ScatteredPlane
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2408_15592.LatticeExamples
public import Papers.arxiv_2408_15592.PosetMinimal
public import Papers.arxiv_2408_15592.RankMinimalChars
public import Papers.arxiv_2408_15592.UpperBound

import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Basic
import Papers.arxiv_2408_15592.CuttingBlocking
import Papers.arxiv_2408_15592.EvasiveSubspaces
import Papers.arxiv_2408_15592.LatticeMinimal
import Papers.arxiv_2408_15592.MinLengthBounds

/-!
# Exact Minimal Lengths for Degree $3$, Literature Survey (Lemma 5.1), and Bridges

This module completes the formalization of Yang Xu, Haibin Kan, and Guangyue Han,
*"$r$-Minimal Codes with Respect to Rank Metric"* (`arXiv:2408.15592` v1):

1. **Corollary 5.4(2) and Remark 5.4 (`Section 5.3`)**: over a finite extension
   $\mathbb{E}/\mathbb{F}$ of degree $m = 3$ and any $k \ge 2$,
   $\varpi_{\mathbb{E}/\mathbb{F}}(k, 1) = 2k$, yielding
   $[2k, k]$ minimal rank-metric codes of minimum possible length
   (`minCuttingBlockingDim_one_eq_two_mul_of_finrank_eq_three`,
   `exists_isRankMinimalCode_two_mul_of_finrank_eq_three`), together with the degree-independent
   `k = 3` upper bound $\varpi_{\mathbb{E}/\mathbb{F}}(3, 1) \le m + 3$.
2. **Lemma 5.1(1)–(8) (`Section 5` intro)**: all eight finite-field survey bounds and exact
   values for $\varpi_{\mathbb{E}/\mathbb{F}}(k, 1)$:
   * Lemma 5.1(1) via Corollary 5.1(1a);
   * Lemma 5.1(2) repaired with `[E : F] ≥ 2` together with the compiling counterexample on
     $\mathbb{F}_2 / \mathbb{F}_2$ at $k = 3$ (`lemma_5_1_2_counterexample`, showing
     $\varpi_{\mathbb{F}_2/\mathbb{F}_2}(3, 1) = 3 < 1 + 3$);
   * Lemma 5.1(3) from Corollary 5.4(2) at $k = 4$;
   * Lemma 5.1(4)–(5) from Corollary 5.4(1);
   * Lemma 5.1(6) from Bartoli–Marino–Neri
     (`Projectivization.bartoliMarinoNeri_exists_isEvasive_two_three`);
   * Lemma 5.1(7) from Alfarano–Borello–Neri–Ravagnani
     (`Projectivization.alfaranoBorelloNeriRavagnani_exists_isHScattered_one`);
   * Lemma 5.1(8) from Lia–Longobardi–Marino–Trombetti
     (`Projectivization.liaLongobardiMarinoTrombetti_exists_isHScattered_one`,
     *SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598, Theorem 3.5) for odd `m ≥ 5` with
     `|F| ≥ 4 ∨ ¬ 3 ∣ m`, together with the `m ≡ 1 (mod 6)` subcase
     (`minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_eq_one`);
   * joint non-vacuity witnesses on `GaloisField 2 3`, `GaloisField 2 4`, `GaloisField 2 5`, and
     `GaloisField 2 7`.
3. **Example 3.5 sum-rank reduction and Remark 4.2 tightness**:
   * equivalence between `IsOuterMinimalCode R C r` and `IsSumRankMinimalCode R _ r` under a
     linear identification $P \simeq_R R^m$;
   * sharp $t = 1$ avoidance subset witness (`exists_subset_avoidance_tightness`).

## Main declarations

* `minCuttingBlockingDim_one_eq_two_mul_of_finrank_eq_three`,
  `exists_isRankMinimalCode_two_mul_of_finrank_eq_three`,
  `two_mul_le_length_of_isRankMinimalCode_of_finrank_eq_three`: Corollary 5.4(2).
* `minCuttingBlockingDim_one_ge_add_sub_one`: Lemma 5.1(1).
* `minCuttingBlockingDim_one_ge_add_of_floor_sqrt_le`, `lemma_5_1_2_counterexample`,
  `isRankMinimalCode_top_fin_three_zmod2`: Lemma 5.1(2) repaired and counterexample.
* `minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_three`,
  `minCuttingBlockingDim_three_one_le_add_three`,
  `minCuttingBlockingDim_one_le_add_two_mul_sub_two`,
  `minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_four`,
  `minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_ne`,
  `minCuttingBlockingDim_three_one_eq_add_two_of_odd_ge_five`,
  `minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_eq_one`: Lemma 5.1(3)–(8).
* `LatticeSupport.rowSupport_self`,
  `LatticeSupport.isOuterMinimalCode_iff_isSumRankMinimalCode_of_linearEquiv`: Example 3.5 bridge.
* `exists_subset_avoidance_tightness`: Remark 4.2 tightness witness.

## Source correspondence

* `main.tex`:
  * Section 3.1 Example 3.5 closing paragraph (line 412).
  * Section 4.1 Remark 4.2 (lines 734–736).
  * Section 5 Lemma 5.1(1)–(8) (lines 956–974).
  * Section 5.3 Corollary 5.4(2) and Remark 5.4 (lines 1220–1230).

## Formalization notes

* Lemma 5.1(2) (`main.tex`, line 961) omits `[E : F] ≥ 2`; when
  `E = F = ZMod 2` and `k = 3`, `k ≥ ⌊√1⌋ + 2 = 3` holds while `ϖ_{F₂/F₂}(3, 1) = 3 < 1 + 3`
  (`lemma_5_1_2_counterexample`). The repaired version requires `2 ≤ Module.finrank F E`.
* Lemma 5.1(8) (`main.tex`, line 973) states `"with some additional
  assumptions on E/F"` without recording the explicit condition on `(q, m)` from `[31, Thm. 3.5]`.
  `minCuttingBlockingDim_three_one_eq_add_two_of_odd_ge_five` formalizes the exact condition
  `4 ≤ Nat.card F ∨ ¬ 3 ∣ Module.finrank F E` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2408_15592

open scoped LinearAlgebra.Projectivization Pointwise

/-! ### Helper conversions between `Finite E` and `Finite F` / cutting blocking sets -/

section Helpers

private lemma finite_base_of_finite {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E] :
    Finite F :=
  Finite.of_injective (algebraMap F E) (algebraMap F E).injective

private lemma finiteDimensional_of_finite {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] : FiniteDimensional F E :=
  have _ : Finite F := finite_base_of_finite (F := F) (E := E)
  Module.Finite.of_finite

private lemma isCuttingBlockingSet_one_of_isHScattered_one {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {U : Submodule F (Fin 3 → E)}
    (hU : Projectivization.IsHScattered E 1 U)
    (hUdim : Module.finrank F U = Module.finrank F E + 2) :
    IsCuttingBlockingSet E (U : Set (Fin 3 → E)) 1 := by
  have hEv : IsEvasive E U 1 ((Module.finrank F U : ℤ) - (Module.finrank F E * 1 : ℤ) - 1) := by
    have hproj : Projectivization.IsEvasive E 1 1 U := hU.isEvasive
    have hev := (isEvasive_natCast_iff_projectivization_isEvasive (J := U) (h := 1) (b := 1)).mpr
      hproj
    have hcoeff : ((Module.finrank F U : ℤ) - (Module.finrank F E * 1 : ℤ) - 1) = (1 : ℕ) := by
      omega
    rwa [hcoeff]
  exact (isCuttingBlockingSet_subspace_iff_isEvasive (Module.finrank_fin_fun E)
    (by decide : 1 < 3)).mpr hEv

end Helpers

/-! ### Corollary 5.4(2) and Remark 5.4: Exact minimal length for `[E : F] = 3` -/

section Corollary5_4_2

/-- **Corollary 5.4(2)**: for a finite field extension `E / F` of degree `Module.finrank F E = 3`
and any `k ≥ 2`, the minimal length of `[n, k]` minimal rank-metric codes equals `2 * k`. -/
theorem minCuttingBlockingDim_one_eq_two_mul_of_finrank_eq_three {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Finite F] (hm : Module.finrank F E = 3)
    {k : ℕ} (hk : 2 ≤ k) :
    minCuttingBlockingDim F E k 1 = 2 * k := by
  refine le_antisymm ?_ (two_mul_le_minCuttingBlockingDim_one_of_finrank_eq_three hm hk)
  have hup := minCuttingBlockingDim_one_le (F := F) (E := E) hk
  rw [hm] at hup
  omega

/-- Over a finite field extension `E / F` with `Module.finrank F E = 3` and any `k ≥ 2`, there
exists a `[2 * k, k]` `1`-minimal rank-metric code over `E / F`. -/
theorem exists_isRankMinimalCode_two_mul_of_finrank_eq_three {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] [Finite F] (hm : Module.finrank F E = 3)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : Submodule E (Fin (2 * k) → E),
      Module.finrank E C = k ∧ RankMetric.IsRankMinimalCode F C 1 := by
  refine exists_isRankMinimalCode_of_minCuttingBlockingDim_le (r := 1) hk ?_
  rw [minCuttingBlockingDim_one_eq_two_mul_of_finrank_eq_three hm hk]

/-- Any `[n, k]` `1`-minimal rank-metric code over a field extension `E / F` with
`Module.finrank F E = 3` and `k ≥ 2` has length `n ≥ 2 * k`. -/
theorem two_mul_le_length_of_isRankMinimalCode_of_finrank_eq_three {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] (hm : Module.finrank F E = 3)
    {k n : ℕ} (hk : 2 ≤ k) {C : Submodule E (Fin n → E)} (hC : Module.finrank E C = k)
    (hmin : RankMetric.IsRankMinimalCode F C 1) :
    2 * k ≤ n := by
  have hlow := two_mul_le_minCuttingBlockingDim_one_of_finrank_eq_three (F := F) (E := E) hm hk
  have hle := minCuttingBlockingDim_le_rankWeight_of_isRankMinimalCode (F := F) (r := 1) hk hC hmin
  exact hlow.trans (hle.trans (RankMetric.rankWeight_le_length _))

end Corollary5_4_2

/-! ### Lemma 5.1(1)–(8): Known bounds and exact values over finite fields -/

section Lemma5_1

/-- **Lemma 5.1(1)**: for a finite field extension `E / F` and any `k ≥ 2`,
`Module.finrank F E + k - 1 ≤ minCuttingBlockingDim F E k 1`. -/
theorem minCuttingBlockingDim_one_ge_add_sub_one {F E : Type*} [Field F] [Field E] [Algebra F E]
    [Finite E] {k : ℕ} (hk : 2 ≤ k) :
    Module.finrank F E + k - 1 ≤ minCuttingBlockingDim F E k 1 := by
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  have hm : 1 ≤ Module.finrank F E := Module.finrank_pos
  have h := mul_sub_add_le_minCuttingBlockingDim (F := F) (E := E) (k := k) (r := 1) hk
  omega

/-- **Lemma 5.1(2) (repaired)**: for a finite field extension `E / F` of degree
`2 ≤ Module.finrank F E` and any `k ≥ ⌊Real.sqrt (Module.finrank F E : ℝ)⌋₊ + 2`,
`Module.finrank F E + k ≤ minCuttingBlockingDim F E k 1`. -/
theorem minCuttingBlockingDim_one_ge_add_of_floor_sqrt_le {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : 2 ≤ Module.finrank F E) {k : ℕ}
    (hk : ⌊Real.sqrt (Module.finrank F E : ℝ)⌋₊ + 2 ≤ k) :
    Module.finrank F E + k ≤ minCuttingBlockingDim F E k 1 := by
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  exact add_le_minCuttingBlockingDim_one_of_floor_sqrt_le hm hk

/-- **Counterexample to unguarded Lemma 5.1(2)**: for `F = E = ZMod 2` and `k = 3`, the
extension is finite with `m = 1` and `k ≥ ⌊√m⌋ + 2 = 3`, yet
`minCuttingBlockingDim (ZMod 2) (ZMod 2) 3 1 = 3 < 1 + 3`. -/
theorem lemma_5_1_2_counterexample :
    Module.finrank (ZMod 2) (ZMod 2) = 1 ∧
      ⌊Real.sqrt (Module.finrank (ZMod 2) (ZMod 2) : ℝ)⌋₊ + 2 ≤ 3 ∧
      minCuttingBlockingDim (ZMod 2) (ZMod 2) 3 1 = 3 ∧
      minCuttingBlockingDim (ZMod 2) (ZMod 2) 3 1 < Module.finrank (ZMod 2) (ZMod 2) + 3 := by
  have hm : Module.finrank (ZMod 2) (ZMod 2) = 1 := Module.finrank_self (ZMod 2)
  have hsqrt : ⌊Real.sqrt (1 : ℝ)⌋₊ = 1 := by
    rw [Real.sqrt_one, Nat.floor_one]
  have hdim : minCuttingBlockingDim (ZMod 2) (ZMod 2) 3 1 = 3 := by
    have h := minCuttingBlockingDim_eq_of_le_add_one (F := ZMod 2) (E := ZMod 2) (k := 3) (r := 1)
      (by omega) (by decide)
    rw [hm] at h
    omega
  refine ⟨hm, ?_, hdim, ?_⟩
  · rw [hm]
    norm_num [hsqrt]
  · rw [hm, hdim]
    decide

private lemma rowSupport_self_aux {R : Type*} [Field R] {m : ℕ} (x : Fin m → R) :
    _root_.RankMetric.rowSupport R R x = R ∙ x := by
  ext v
  rw [_root_.RankMetric.mem_rowSupport_iff, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 1, funext fun j ↦ ?_⟩
    calc f 1 • x j = x j • f 1 := by simp [smul_eq_mul, mul_comm]
      _ = f (x j • 1) := (f.map_smul (x j) 1).symm
      _ = f (x j) := by simp
      _ = v j := hf j
  · rintro ⟨c, rfl⟩
    refine ⟨LinearMap.mulLeft R c, fun j ↦ ?_⟩
    simp

/-- Accompanying `[3, 3]` binary linear code witnessing `lemma_5_1_2_counterexample`: the whole
space `⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)` is a `3`-dimensional `1`-minimal code of length
`3 < 1 + 3`. -/
theorem isRankMinimalCode_top_fin_three_zmod2 :
    Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 ∧
      RankMetric.IsRankMinimalCode (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) 1 := by
  have hdim : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin 3 → ZMod 2)) = 3 := by
    rw [finrank_top, Module.finrank_fin_fun]
  refine ⟨hdim, ?_⟩
  rw [RankMetric.isRankMinimalCode_one]
  intro α β _ hα0 _ hβ0 hsupp
  simp_rw [rowSupport_self_aux] at hsupp ⊢
  exact Submodule.eq_of_le_of_finrank_eq hsupp
    (by rw [finrank_span_singleton hβ0, finrank_span_singleton hα0])

/-- **Lemma 5.1(3)**: for a finite field extension `E / F` with `Module.finrank F E = 3`,
`minCuttingBlockingDim F E 4 1 = 8`. -/
theorem minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_three {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] (hm : Module.finrank F E = 3) :
    minCuttingBlockingDim F E 4 1 = 8 := by
  have _ : Finite F := finite_base_of_finite (F := F) (E := E)
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  simpa using minCuttingBlockingDim_one_eq_two_mul_of_finrank_eq_three (F := F) (E := E) hm
    (k := 4) (by decide)

/-- **Lemma 5.1(4) (and Remark 5.4(1) at `k = 3`)**: for every finite field extension `E / F`
(in particular for `4 ≤ Module.finrank F E`),
`minCuttingBlockingDim F E 3 1 ≤ Module.finrank F E + 3`. -/
theorem minCuttingBlockingDim_three_one_le_add_three {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] :
    minCuttingBlockingDim F E 3 1 ≤ Module.finrank F E + 3 := by
  have _ : Finite F := finite_base_of_finite (F := F) (E := E)
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  have h := minCuttingBlockingDim_one_le (F := F) (E := E) (k := 3) (by decide)
  omega

/-- **Lemma 5.1(5)**: for a finite field extension `E / F` and any `k ≥ 2`,
`minCuttingBlockingDim F E k 1 ≤ Module.finrank F E + 2 * k - 2`. -/
theorem minCuttingBlockingDim_one_le_add_two_mul_sub_two {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] {k : ℕ} (hk : 2 ≤ k) :
    minCuttingBlockingDim F E k 1 ≤ Module.finrank F E + 2 * k - 2 := by
  have _ : Finite F := finite_base_of_finite (F := F) (E := E)
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  have hm : 1 ≤ Module.finrank F E := Module.finrank_pos
  have h := minCuttingBlockingDim_one_le (F := F) (E := E) hk
  omega

/-- **Lemma 5.1(6)** (Bartoli–Marino–Neri `[8, Proposition 4.9]`): if `E / F` is a finite field
extension of degree `Module.finrank F E = 4` and `Nat.card F = 2 ^ (2 * e + 1)` for some `e : ℕ`,
then `minCuttingBlockingDim F E 4 1 = 8`. -/
theorem minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_four {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] (hm : Module.finrank F E = 4)
    (hq : ∃ e : ℕ, Nat.card F = 2 ^ (2 * e + 1)) :
    minCuttingBlockingDim F E 4 1 = 8 := by
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hUev, hUdim⟩ :=
      Projectivization.bartoliMarinoNeri_exists_isEvasive_two_three F E hm hq
    have hEv : IsEvasive E U 2 ((Module.finrank F U : ℤ) - (Module.finrank F E * 1 : ℤ) - 1) := by
      have hev := (isEvasive_natCast_iff_projectivization_isEvasive
        (J := U) (h := 2) (b := 3)).mpr hUev
      have hcoeff : ((Module.finrank F U : ℤ) - (Module.finrank F E * 1 : ℤ) - 1) = (3 : ℕ) := by
        omega
      rwa [hcoeff]
    have hblk : IsCuttingBlockingSet E (U : Set (Fin 4 → E)) 1 :=
      (isCuttingBlockingSet_subspace_iff_isEvasive (Module.finrank_fin_fun E)
        (by decide : 1 < 4)).mpr hEv
    exact (minCuttingBlockingDim_le hblk).trans_eq hUdim
  · have hlow := add_le_minCuttingBlockingDim_one_of_sqrt_le (F := F) (E := E) (k := 4)
      (by omega) (by rw [hm, show (4 : ℕ) = 2 * 2 from rfl, Nat.sqrt_eq])
    rw [hm] at hlow
    exact hlow

/-- **Lemma 5.1(7)** (Alfarano–Borello–Neri–Ravagnani `[3, Theorem 6.7]`): if `E / F` is a finite
field extension of degree `m = Module.finrank F E ≥ 4` with `m % 6 ≠ 3` and `m % 6 ≠ 5`, then
`minCuttingBlockingDim F E 3 1 = Module.finrank F E + 2`. -/
theorem minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_ne {F E : Type*} [Field F] [Field E]
    [Algebra F E] [Finite E] (hm : 4 ≤ Module.finrank F E)
    (hmod3 : Module.finrank F E % 6 ≠ 3) (hmod5 : Module.finrank F E % 6 ≠ 5) :
    minCuttingBlockingDim F E 3 1 = Module.finrank F E + 2 := by
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  refine le_antisymm ?_ ?_
  · obtain ⟨U, hUsc, hUdim⟩ :=
      Projectivization.alfaranoBorelloNeriRavagnani_exists_isHScattered_one F E hm hmod3 hmod5
    exact (minCuttingBlockingDim_le
      (isCuttingBlockingSet_one_of_isHScattered_one hUsc hUdim)).trans_eq hUdim
  · have hlow := mul_sub_add_le_minCuttingBlockingDim (F := F) (E := E) (k := 3) (r := 1)
      (by decide)
    omega

/-- **Lemma 5.1(8)** (Lia–Longobardi–Marino–Trombetti `[31, Theorem 3.5]`,
*SIAM J. Discrete Math.* 38 (2024), no. 4, 2578–2598): for any finite field extension `E / F` with
`5 ≤ Module.finrank F E`, `Odd (Module.finrank F E)`, and
`4 ≤ Nat.card F ∨ ¬ 3 ∣ Module.finrank F E`,
`minCuttingBlockingDim F E 3 1 = Module.finrank F E + 2`. -/
theorem minCuttingBlockingDim_three_one_eq_add_two_of_odd_ge_five
    {F E : Type*} [Field F] [Field E] [Algebra F E] [Finite E]
    (hm : 5 ≤ Module.finrank F E) (hodd : Odd (Module.finrank F E))
    (hqm : 4 ≤ Nat.card F ∨ ¬ 3 ∣ Module.finrank F E) :
    minCuttingBlockingDim F E 3 1 = Module.finrank F E + 2 := by
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  obtain ⟨U, hUsc, hUdim⟩ :=
    Projectivization.liaLongobardiMarinoTrombetti_exists_isHScattered_one F E hm hodd hqm
  refine le_antisymm ?_ ?_
  · exact (minCuttingBlockingDim_le
      (isCuttingBlockingSet_one_of_isHScattered_one hUsc hUdim)).trans_eq hUdim
  · have hlow := mul_sub_add_le_minCuttingBlockingDim (F := F) (E := E) (k := 3) (r := 1)
      (by decide)
    omega

/-- **Unconditional odd-degree subcase of Lemma 5.1(8)**: for any finite field extension `E / F`
with `4 ≤ Module.finrank F E` and `Module.finrank F E % 6 = 1`,
`minCuttingBlockingDim F E 3 1 = Module.finrank F E + 2`. -/
theorem minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_eq_one {F E : Type*} [Field F]
    [Field E] [Algebra F E] [Finite E] (hm : 4 ≤ Module.finrank F E)
    (hmod : Module.finrank F E % 6 = 1) :
    minCuttingBlockingDim F E 3 1 = Module.finrank F E + 2 := by
  have _ : FiniteDimensional F E := finiteDimensional_of_finite (F := F) (E := E)
  obtain ⟨U, hUsc, hUdim⟩ :=
    Projectivization.exists_isHScattered_one_finrank_add_two_of_mod_six_eq_one F E hm hmod
  refine le_antisymm ?_ ?_
  · exact (minCuttingBlockingDim_le
      (isCuttingBlockingSet_one_of_isHScattered_one hUsc hUdim)).trans_eq hUdim
  · have hlow := mul_sub_add_le_minCuttingBlockingDim (F := F) (E := E) (k := 3) (r := 1)
      (by decide)
    omega

/-- Joint non-vacuity witness for Corollary 5.4(2) and Lemma 5.1(3) on `GaloisField 2 3 / ZMod 2`.
-/
theorem lemma_5_1_galoisField_two_three_witness :
    Module.finrank (ZMod 2) (GaloisField 2 3) = 3 ∧
      minCuttingBlockingDim (ZMod 2) (GaloisField 2 3) 4 1 = 8 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 3) = 3 := GaloisField.finrank 2 (by decide)
  exact ⟨hm, minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_three hm⟩

/-- Joint non-vacuity witness for Lemma 5.1(6)–(7) on `GaloisField 2 4 / ZMod 2`. -/
theorem lemma_5_1_galoisField_two_four_witness :
    Module.finrank (ZMod 2) (GaloisField 2 4) = 4 ∧
      minCuttingBlockingDim (ZMod 2) (GaloisField 2 4) 4 1 = 8 ∧
      minCuttingBlockingDim (ZMod 2) (GaloisField 2 4) 3 1 = 6 := by
  have hm : Module.finrank (ZMod 2) (GaloisField 2 4) = 4 := GaloisField.finrank 2 (by decide)
  have hq : ∃ e : ℕ, Nat.card (ZMod 2) = 2 ^ (2 * e + 1) :=
    ⟨0, by rw [Nat.card_zmod 2]; decide⟩
  exact ⟨hm, minCuttingBlockingDim_four_one_eq_eight_of_finrank_eq_four hm hq, by
    simpa [hm] using minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_ne
      (F := ZMod 2) (E := GaloisField 2 4) (by omega) (by rw [hm]; decide) (by rw [hm]; decide)⟩

/-- Joint non-vacuity witness for the odd-degree scattered-plane case (Lemma 5.1(8)) on
`GaloisField 2 7 / ZMod 2` and `GaloisField 2 5 / ZMod 2`. -/
theorem lemma_5_1_galoisField_two_seven_witness :
    Module.finrank (ZMod 2) (GaloisField 2 7) = 7 ∧
      Odd (Module.finrank (ZMod 2) (GaloisField 2 7)) ∧
      minCuttingBlockingDim (ZMod 2) (GaloisField 2 7) 3 1 = 9 ∧
      (5 ≤ Module.finrank (ZMod 2) (GaloisField 2 5) ∧
        Odd (Module.finrank (ZMod 2) (GaloisField 2 5)) ∧
        minCuttingBlockingDim (ZMod 2) (GaloisField 2 5) 3 1 = 7) := by
  have hm7 : Module.finrank (ZMod 2) (GaloisField 2 7) = 7 := GaloisField.finrank 2 (by decide)
  have hm5 : Module.finrank (ZMod 2) (GaloisField 2 5) = 5 := GaloisField.finrank 2 (by decide)
  refine ⟨hm7, by rw [hm7]; exact ⟨3, rfl⟩, ?_, ?_⟩
  · have heq := minCuttingBlockingDim_three_one_eq_add_two_of_mod_six_eq_one
      (F := ZMod 2) (E := GaloisField 2 7) (by omega) (by rw [hm7])
    rw [hm7] at heq
    exact heq
  · have hodd5 : Odd (Module.finrank (ZMod 2) (GaloisField 2 5)) := by
      rw [hm5]
      exact ⟨2, rfl⟩
    refine ⟨by omega, hodd5, ?_⟩
    have heq := minCuttingBlockingDim_three_one_eq_add_two_of_odd_ge_five
      (F := ZMod 2) (E := GaloisField 2 5) (by omega) hodd5
      (Or.inr (by rw [hm5]; decide))
    rw [hm5] at heq
    exact heq

end Lemma5_1

/-! ### Example 3.5 sum-rank specialization and Remark 4.2 tightness -/

section ClosingRemarks

namespace LatticeSupport

/-- When `E = F = R`, `_root_.RankMetric.rowSupport R R x` coincides with `R ∙ x`. -/
theorem rowSupport_self {R : Type*} [Field R] {m : ℕ} (x : Fin m → R) :
    _root_.RankMetric.rowSupport R R x = R ∙ x :=
  rowSupport_self_aux x

/-- **Example 3.5 closing equivalence**: identifying `P` with `Fin m → R` via
`e : P ≃ₗ[R] (Fin m → R)` and setting `E = F = R` and `w _ = m` identifies outer `r`-minimal codes
over `P / R` with `r`-minimal sum-rank metric codes over `R / R` of block sizes `(m, ..., m)`. -/
theorem isOuterMinimalCode_iff_isSumRankMinimalCode_of_linearEquiv {R P : Type*} [Field R] [Field P]
    [Algebra R P] [FiniteDimensional R P] {t m : ℕ} (e : P ≃ₗ[R] (Fin m → R))
    (C : Submodule R (Fin t → P)) (r : ℕ) :
    IsOuterMinimalCode R C r ↔
      IsSumRankMinimalCode R (C.map (LinearEquiv.piCongrRight fun _ ↦ e).toLinearMap) r := by
  let ePi : (Fin t → P) ≃ₗ[R] (∀ _ : Fin t, Fin m → R) :=
    LinearEquiv.piCongrRight fun _ ↦ e
  let w : Fin t → ℕ := fun _ ↦ m
  let hOut := hasLatticeLength_outer R P t
  let hSR := hasLatticeLength_sumRank R w
  have hmap_supp : ∀ (D : Submodule R (Fin t → P)) (i : Fin t),
      setSupport hSR (sumRankWordSupport R)
          ((D.map ePi.toLinearMap : Submodule R (∀ _ : Fin t, Fin m → R)) :
            Set (∀ _ : Fin t, Fin m → R)) i =
        (setSupport hOut (outerWordSupport R) (D : Set (Fin t → P)) i).map e.toLinearMap := by
    intro D i
    rw [setSupport_sumRankWordSupport_apply, setSupport_outerWordSupport_apply,
      RankMetric.rankSupport_def, Submodule.map_span]
    have himg : e.toLinearMap '' ((fun β : Fin t → P ↦ β i) '' (D : Set (Fin t → P))) =
        (fun θ : ∀ _ : Fin t, Fin m → R ↦ θ i) ''
          ((D.map ePi.toLinearMap : Submodule R (∀ _ : Fin t, Fin m → R)) :
            Set (∀ _ : Fin t, Fin m → R)) := by
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Submodule.mem_map, LinearEquiv.coe_coe, ePi]
      constructor
      · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
        exact ⟨fun j ↦ e (β j), ⟨β, hβ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨β, hβ, rfl⟩, rfl⟩
        exact ⟨β i, ⟨β, hβ, rfl⟩, rfl⟩
    rw [himg, Submodule.span_eq_iSup_of_singleton_spans]
    refine iSup_congr fun x ↦ ?_
    ext z
    simp [rowSupport_self]
  have hle_iff : ∀ B D : Submodule R (Fin t → P),
      setSupport hOut (outerWordSupport R) (B : Set (Fin t → P)) ≤
          setSupport hOut (outerWordSupport R) (D : Set (Fin t → P)) ↔
        setSupport hSR (sumRankWordSupport R)
            ((B.map ePi.toLinearMap : Submodule R (∀ _ : Fin t, Fin m → R)) :
              Set (∀ _ : Fin t, Fin m → R)) ≤
          setSupport hSR (sumRankWordSupport R)
            ((D.map ePi.toLinearMap : Submodule R (∀ _ : Fin t, Fin m → R)) :
              Set (∀ _ : Fin t, Fin m → R)) := by
    intro B D
    simp_rw [Pi.le_def, hmap_supp]
    exact forall_congr' fun i ↦ (Submodule.map_le_map_iff_of_injective e.injective _ _).symm
  have heq_iff : ∀ B D : Submodule R (Fin t → P),
      setSupport hOut (outerWordSupport R) (B : Set (Fin t → P)) =
          setSupport hOut (outerWordSupport R) (D : Set (Fin t → P)) ↔
        setSupport hSR (sumRankWordSupport R)
            ((B.map ePi.toLinearMap : Submodule R (∀ _ : Fin t, Fin m → R)) :
              Set (∀ _ : Fin t, Fin m → R)) =
          setSupport hSR (sumRankWordSupport R)
            ((D.map ePi.toLinearMap : Submodule R (∀ _ : Fin t, Fin m → R)) :
              Set (∀ _ : Fin t, Fin m → R)) := by
    intro B D
    simp_rw [funext_iff, hmap_supp]
    exact forall_congr' fun i ↦ (Submodule.map_injective_of_injective e.injective).eq_iff.symm
  rw [isOuterMinimalCode_iff, isSumRankMinimalCode_iff, isSigmaMinimalCode_iff,
    isSigmaMinimalCode_iff]
  simp only [isSigmaMinimalSubcode_iff]
  constructor
  · intro h D' hD'C hD'r
    let D := D'.comap ePi.toLinearMap
    have hD_map : D.map ePi.toLinearMap = D' :=
      Submodule.map_comap_eq_self (hD'C.trans (le_top.trans_eq (LinearEquiv.range ePi).symm))
    have hDC : D ≤ C := by
      intro x hx
      have hx' : ePi x ∈ C.map ePi.toLinearMap := hD'C hx
      rw [Submodule.mem_map] at hx'
      rcases hx' with ⟨y, hyC, hyx⟩
      exact ePi.injective hyx ▸ hyC
    have hDdim : Module.finrank R D = r := by
      rw [← hD'r, ← hD_map, LinearEquiv.finrank_map_eq]
    refine ⟨hD'C, fun B' hB'C hB'dim hsupp ↦ ?_⟩
    let B := B'.comap ePi.toLinearMap
    have hB_map : B.map ePi.toLinearMap = B' :=
      Submodule.map_comap_eq_self (hB'C.trans (le_top.trans_eq (LinearEquiv.range ePi).symm))
    have hBC : B ≤ C := by
      intro x hx
      have hx' : ePi x ∈ C.map ePi.toLinearMap := hB'C hx
      rw [Submodule.mem_map] at hx'
      rcases hx' with ⟨y, hyC, hyx⟩
      exact ePi.injective hyx ▸ hyC
    have hBdim : Module.finrank R B = Module.finrank R D := by
      rw [← LinearEquiv.finrank_map_eq ePi B, ← LinearEquiv.finrank_map_eq ePi D, hB_map, hD_map,
        hB'dim]
    rw [← hB_map, ← hD_map] at hsupp ⊢
    exact (heq_iff B D).mp ((h D hDC hDdim).2 B hBC hBdim ((hle_iff B D).mpr hsupp))
  · intro h D hDC hDr
    refine ⟨hDC, fun B hBC hBdim hsupp ↦ ?_⟩
    have hD'C : D.map ePi.toLinearMap ≤ C.map ePi.toLinearMap := Submodule.map_mono hDC
    have hB'C : B.map ePi.toLinearMap ≤ C.map ePi.toLinearMap := Submodule.map_mono hBC
    have hD'r : Module.finrank R (D.map ePi.toLinearMap) = r := by
      rw [LinearEquiv.finrank_map_eq, hDr]
    have hB'dim : Module.finrank R (B.map ePi.toLinearMap) =
        Module.finrank R (D.map ePi.toLinearMap) := by
      rw [LinearEquiv.finrank_map_eq, LinearEquiv.finrank_map_eq, hBdim]
    exact (heq_iff B D).mpr
      ((h (D.map ePi.toLinearMap) hD'C hD'r).2 (B.map ePi.toLinearMap) hB'C hB'dim
        ((hle_iff B D).mp hsupp))

end LatticeSupport

/-- **Remark 4.2 tightness (`t = 1` case of Proposition 4.1)**: in any `k`-dimensional vector space
`X` over a finite field `P` (`1 ≤ k`), selecting one nonzero vector from each `1`-dimensional
`P`-subspace together with `0` produces a subset `H ⊆ X` with stabilizer size `w = 1` and
`|H| = (|P|^k - 1) / (|P| - 1) + 1`, meeting every `1`-dimensional subspace `L ≤ X` nontrivially.
-/
theorem exists_subset_avoidance_tightness {P X : Type*} [Field P] [Fintype P] [AddCommGroup X]
    [Module P X] [FiniteDimensional P X] {k : ℕ} (hk : Module.finrank P X = k) (hk1 : 1 ≤ k) :
    ∃ H : Set X, (0 : X) ∈ H ∧
      Nat.card H = (Fintype.card P ^ k - 1) / (Fintype.card P - 1) + 1 ∧
      Nat.card {a : P // a ≠ 0 ∧ a • H = H} = 1 ∧
      ∀ L : Submodule P X, Module.finrank P L = 1 → H ∩ (L : Set X) ≠ {0} := by
  classical
  have _ : Finite X := Module.finite_of_finite P
  let f : ℙ P X → X := fun p ↦ p.rep
  have hf_ne : ∀ p : ℙ P X, f p ≠ 0 := fun p ↦ p.rep_ne_zero
  have hf_span : ∀ p : ℙ P X, P ∙ f p = p.submodule := fun p ↦ by
    rw [← Projectivization.submodule_mk (K := P) p.rep p.rep_ne_zero, p.mk_rep]
  have hf_inj : Function.Injective f := by
    intro p₁ p₂ h
    have h1 := hf_span p₁
    have h2 := hf_span p₂
    rw [h] at h1
    exact Projectivization.submodule_injective (h1.symm.trans h2)
  let S : Set X := Set.range f
  let H : Set X := insert 0 S
  have h0S : (0 : X) ∉ S := by
    rintro ⟨p, hp⟩
    exact hf_ne p hp
  have hS_card : S.ncard = (Fintype.card P ^ k - 1) / (Fintype.card P - 1) := by
    rw [Set.ncard_range_of_injective hf_inj]
    let eSub : ℙ P X ≃ {L : Submodule P X // Module.finrank P L = 1} :=
      { toFun := fun p ↦ ⟨p.submodule, p.finrank_submodule⟩
        invFun := fun ⟨L, hL⟩ ↦ Projectivization.mk'' L hL
        left_inv := fun p ↦ Projectivization.mk''_submodule p
        right_inv := fun ⟨L, hL⟩ ↦ Subtype.ext (Projectivization.submodule_mk'' L hL) }
    rw [Nat.card_congr eSub, Submodule.natCard_finrank_eq 1, hk, qBinom_one_right,
      Nat.card_eq_fintype_card]
    have hq1 : 1 < Fintype.card P := Fintype.one_lt_card
    have hqpow : 1 ≤ Fintype.card P ^ k := Nat.one_le_pow k _ (Nat.le_of_lt hq1)
    have hmul : (∑ i ∈ Finset.range k, Fintype.card P ^ i) * (Fintype.card P - 1) =
        Fintype.card P ^ k - 1 := by
      zify [Nat.le_of_lt hq1, hqpow]
      exact geom_sum_mul (Fintype.card P : ℤ) k
    rw [← hmul, Nat.mul_div_cancel _ (by omega)]
  have hH_card : Nat.card H = (Fintype.card P ^ k - 1) / (Fintype.card P - 1) + 1 := by
    rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem h0S (Set.toFinite S), hS_card]
  have ha_eq_one : ∀ a : P, a ≠ 0 → a • H = H → a = 1 := by
    intro a ha0 haH
    obtain ⟨L₀, _, hL₀⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule P X) (h := 1)
      (by rw [finrank_top, hk]; exact hk1)
    let p₀ : ℙ P X := Projectivization.mk'' L₀ hL₀
    have hp₀_mem : f p₀ ∈ H := Or.inr ⟨p₀, rfl⟩
    have haf_mem : a • f p₀ ∈ H := by
      rw [← haH]
      exact Set.smul_mem_smul_set hp₀_mem
    have haf_ne : a • f p₀ ≠ 0 := smul_ne_zero ha0 (hf_ne p₀)
    rcases haf_mem with hzero | ⟨p₁, hp₁⟩
    · exact absurd hzero haf_ne
    · have hspan1 : P ∙ (a • f p₀) = P ∙ f p₀ :=
        Submodule.span_singleton_smul_eq (IsUnit.mk0 a ha0) (f p₀)
      have hp_eq : p₁ = p₀ := Projectivization.submodule_injective (by
        rw [← hf_span p₁, hp₁, hspan1, hf_span p₀])
      subst hp_eq
      have hsub : (a - 1) • f p₀ = 0 := by
        rw [sub_smul, one_smul, sub_eq_zero]
        exact hp₁.symm
      rcases smul_eq_zero.mp hsub with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h (hf_ne p₀)
  have hw_card : Nat.card {a : P // a ≠ 0 ∧ a • H = H} = 1 := by
    have : Nonempty {a : P // a ≠ 0 ∧ a • H = H} := ⟨⟨1, one_ne_zero, one_smul P H⟩⟩
    have : Subsingleton {a : P // a ≠ 0 ∧ a • H = H} :=
      ⟨fun ⟨a, ha0, haH⟩ ⟨b, hb0, hbH⟩ ↦
        Subtype.ext ((ha_eq_one a ha0 haH).trans (ha_eq_one b hb0 hbH).symm)⟩
    exact Nat.card_unique
  refine ⟨H, Set.mem_insert 0 S, hH_card, hw_card, fun L hL hdisj ↦ ?_⟩
  let p : ℙ P X := Projectivization.mk'' L hL
  have hfp_H : f p ∈ H := Or.inr ⟨p, rfl⟩
  have hfp_L : f p ∈ L := by
    rw [← Projectivization.submodule_mk'' L hL, ← hf_span p]
    exact Submodule.mem_span_singleton_self (f p)
  have hfp_inter : f p ∈ H ∩ (L : Set X) := ⟨hfp_H, hfp_L⟩
  rw [hdisj, Set.mem_singleton_iff] at hfp_inter
  exact hf_ne p hfp_inter

end ClosingRemarks

end Papers.arxiv_2408_15592
