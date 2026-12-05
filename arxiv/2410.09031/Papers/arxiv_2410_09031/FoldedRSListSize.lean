module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shashank Srivastava, "Improved List Size
   for Folded Reed-Solomon Codes", arXiv:2410.09031 (v1), https://arxiv.org/abs/2410.09031.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Basic
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.LinearAlgebraic
public import PaperLib.InformationTheory.Coding.FoldedReedSolomon.Wronskian
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2410_09031.AffineBallIntersection

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Improved List Size for Folded Reed–Solomon Codes

This module formalizes the main theorems and corollaries of Shashank Srivastava,
"Improved List Size for Folded Reed-Solomon Codes" (`arXiv:2410.09031v1`), proving that
`m`-folded Reed–Solomon (`FRS`) codes of rate `R` can be list decoded up to radius
`(k / (k + 1)) * (1 - (m / (m - k + 1)) * R)` with lists of size at most `(k - 1) ^ 2 + 1`,
and up to list-decoding capacity `1 - R - ε` with lists of size `< 4 / ε ^ 2 + 1`.

## Main declarations

* `Papers.arxiv_2410_09031.codeRate_frsCode`,
  `Papers.arxiv_2410_09031.one_sub_rate_lt_codeFractionalDist_frsCode`,
  `Papers.arxiv_2410_09031.guruswami_listDecodingBall_subset_affineSubspace`,
  `Papers.arxiv_2410_09031.guruswami_listDecodingBall_subset_affineSubspace_finrank_eq`:
  rate, minimum distance, and Guruswami's linear-algebraic list-decoding subspace containment
  for `m`-folded Reed–Solomon codes.
* `Papers.arxiv_2410_09031.frsCode_listDecodingBall_two_thirds_card_le`:
  Section 4 corollary showing that for `k = 2` (`m ≥ 2`), any list-decoding ball of radius
  `(2 / 3) * (1 - (m / (m - 1)) * R)` has cardinality at most `2`.
* `Papers.arxiv_2410_09031.foldedWronskian_ne_zero_iff_linearIndependent`,
  `Papers.arxiv_2410_09031.le_rootMultiplicity_foldedWronskian`,
  `Papers.arxiv_2410_09031.guruswamiKopparty_rankDeficit_le`,
  `Papers.arxiv_2410_09031.badBlock_card_div_lt_rate`:
  the folded Wronskian criterion, root-multiplicity bound `d - rank(A_i) ≤ mult(γ^{i m + j})`,
  Guruswami–Kopparty subspace-design rank-deficit bound, and zero-rank block fraction bound
  `|B| / N < R`.
* `Papers.arxiv_2410_09031.affine_inter_listDecodingBall_frsCode_le`:
  main inductive theorem: for `d < k ≤ m`, every `d`-dimensional affine subspace
  `H ⊆ frsCode γ m N K` intersects the open ball of radius
  `(k / (k + 1)) * (1 - (m / (m - k + 1)) * R)` in at most `(k - 1) * d + 1` codewords.
* `Papers.arxiv_2410_09031.frsCode_listDecodingBall_card_le`:
  main corollary: for `1 ≤ k ≤ m`, any open ball of radius
  `(k / (k + 1)) * (1 - (m / (m - k + 1)) * R)` in `frsCode γ m N K` has cardinality at most
  `(k - 1) ^ 2 + 1`.
* `Papers.arxiv_2410_09031.frsCode_listDecodingBall_sub_eps_card_le`,
  `Papers.arxiv_2410_09031.frsCode_listDecodingBall_capacity_card_lt`,
  `Papers.arxiv_2410_09031.exists_explicit_frsCode_fixed_k_list_size`,
  `Papers.arxiv_2410_09031.exists_explicit_frsCode_capacity_list_size`:
  fixed-`k` `(k / (k + 1)) * (1 - R - ε)` (`≤ (k - 1) ^ 2 + 1`) and capacity-achieving
  `1 - R - ε` (`< 4 / ε ^ 2 + 1`) list-size bounds together with explicit finite-field `ZMod p`
  constructions via primitive roots.
* `Papers.arxiv_2410_09031.frsCode_zmod_thirtyseven_dimTwo_inter_witness`,
  `Papers.arxiv_2410_09031.frsCode_zmod_thirtyseven_list_witness`:
  concrete non-vacuity witnesses over `ZMod 37` (`γ = 2`, `m = 5`, `N = 7`, `K = 7`, `k = 3`,
  `d = 2`) beyond unique decoding.

## Source correspondence

* `arXiv:2410.09031v1`, Abstract (`main.tex`), Section 2 (`overview.tex`), Section 3
  (`prelims.tex`), Section 4
  (`main.tex`, Corollary at lines 80–94), and Section 5 (`main.tex`, Guruswami–Kopparty Theorem,
  and Corollary at lines 291–305).

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2410_09031/Errata.lean` for the exact
dimension `k - 1` edge case when `R * n < k - 1` in `\label{thm:lin_alg_rs}` and the positive
characteristic ordinary-derivative argument in the proof of `\label{claim:root_with_mult}`.
-/

public section

noncomputable section

open Polynomial InformationTheory
open scoped BigOperators

namespace Papers.arxiv_2410_09031

/-! ### 1. Folded Reed–Solomon rate, minimum distance, and linear-algebraic containment -/

section PrelimBridges

/-- Over `Fin N → Fin m → F`, `fractionalHammingDist c g` unfolds to `(hammingDist c g : ℝ) / N`. -/
theorem fractionalHammingDist_frs_eq {F : Type*} [DecidableEq F] {N m : ℕ}
    (c g : Fin N → Fin m → F) :
    fractionalHammingDist c g = (hammingDist c g : ℝ) / N := by
  rw [fractionalHammingDist_def, Fintype.card_fin]

/-- Any two distinct codewords `x, y ∈ frsCode γ m N K` (`1 ≤ m`, `1 ≤ N`, injective evaluation
powers) have fractional Hamming distance strictly greater than `1 - K / (m * N)`. -/
theorem one_sub_rate_lt_fractionalHammingDist_frsCode
    {F : Type*} [Field F] [DecidableEq F] {γ : F} {m N K : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (hm : 1 ≤ m) (hN : 1 ≤ N)
    {x y : Fin N → Fin m → F} (hx : x ∈ frsCode γ m N K) (hy : y ∈ frsCode γ m N K)
    (hxy : x ≠ y) :
    1 - (K : ℝ) / ((m : ℝ) * N) < fractionalHammingDist x y := by
  have hlt := lt_hammingDist_frsCode_real hinj hm hN hx hy hxy
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [fractionalHammingDist_frs_eq]
  exact (lt_div_iff₀' hN_pos).mpr hlt

/-- For `1 ≤ K ≤ m * N` and injective evaluation powers, the fractional minimum distance of
`frsCode γ m N K` is strictly greater than `1 - K / (m * N)`. -/
theorem one_sub_rate_lt_codeFractionalDist_frsCode
    {F : Type*} [Field F] [DecidableEq F] {γ : F} {m N K : ℕ}
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (hK1 : 1 ≤ K) (hK : K ≤ m * N) :
    1 - (K : ℝ) / ((m : ℝ) * N) <
      codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → F)) := by
  have hN : 1 ≤ N := Nat.pos_of_mul_pos_left (lt_of_lt_of_le hK1 hK)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hlt := lt_hammingMinDist_frsCode_real hinj hK1 hK
  rw [codeFractionalDist_def, Fintype.card_fin]
  exact (lt_div_iff₀' hN_pos).mpr hlt

/-- Over a finite field `F` (`1 < Fintype.card F`) with `1 ≤ m`, `1 ≤ N`, `K ≤ m * N`, and
injective evaluation powers, `codeRate (frsCode γ m N K : Set (Fin N → Fin m → F))` equals
`(K : ℝ) / ((m : ℝ) * N)`. -/
theorem codeRate_frsCode
    {F : Type*} [Field F] [Fintype F] (hq : 1 < Fintype.card F)
    {γ : F} {m N K : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ)) :
    codeRate (frsCode γ m N K : Set (Fin N → Fin m → F)) = (K : ℝ) / ((m : ℝ) * N) := by
  rw [codeRate_def, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard_sub : Nat.card (frsCode γ m N K : Set (Fin N → Fin m → F)) =
      Nat.card (frsCode γ m N K) := (rfl)
  rw [hcard_sub, natCard_frsCode hinj hK, Nat.card_eq_fintype_card (α := F)]
  set q : ℝ := (Fintype.card F : ℝ)
  have hq1 : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans hq1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
  have hbase_cast : ((Fintype.card F ^ m : ℕ) : ℝ) = q ^ (m : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_natCast]
  have harg_cast : ((Fintype.card F ^ K : ℕ) : ℝ) = q ^ (K : ℝ) := by
    rw [Nat.cast_pow, Real.rpow_natCast]
  have hqm1 : (1 : ℝ) < q ^ (m : ℝ) := by
    rw [← Real.rpow_zero q]
    exact Real.rpow_lt_rpow_of_exponent_lt hq1 hm_pos
  have hqm0 : (0 : ℝ) < q ^ (m : ℝ) := zero_lt_one.trans hqm1
  have hqK0 : (0 : ℝ) < q ^ (K : ℝ) := Real.rpow_pos_of_pos hq0 _
  have hlog : Real.logb (q ^ (m : ℝ)) (q ^ (K : ℝ)) = (K : ℝ) / (m : ℝ) := by
    rw [Real.logb_eq_iff_rpow_eq hqm0 hqm1.ne' hqK0, ← Real.rpow_mul hq0.le,
      mul_div_cancel₀ _ hm_ne]
  rw [hbase_cast, harg_cast, hlog, div_div, mul_comm (m : ℝ) (N : ℝ)]

/-- **Guruswami's linear-algebraic list-decoding theorem**:
for `1 ≤ k ≤ m`, `1 ≤ N`, `K ≤ m * N`, and injective evaluation powers, every received word
`g : Fin N → Fin m → F` admits a nonempty affine subspace `H ⊆ frsCode γ m N K` of direction
dimension at most `k - 1` containing
`listDecodingBall (frsCode γ m N K : Set _) g ((k / (k + 1)) * (1 - (m / (m - k + 1)) * R))`. -/
theorem guruswami_listDecodingBall_subset_affineSubspace
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Fin N → Fin m → F),
      (H : Set (Fin N → Fin m → F)).Nonempty ∧
      (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K ∧
      Module.finrank F H.direction ≤ k - 1 ∧
      listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))) ⊆
        (H : Set (Fin N → Fin m → F)) := by
  simp_rw [listDecodingBall_def, fractionalHammingDist_frs_eq, hammingDist_comm g]
  exact exists_affineSubspace_frsCode_list_subset γ m N K k hk1 hkm hN hK hinj g

/-- **Exact-dimension variant of Guruswami's linear-algebraic theorem**:
when additionally `k - 1 ≤ K`, the capturing affine subspace `H ⊆ frsCode γ m N K` can be chosen
to have exact direction dimension `Module.finrank F H.direction = k - 1`. -/
theorem guruswami_listDecodingBall_subset_affineSubspace_finrank_eq
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hkK : k - 1 ≤ K)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∃ H : AffineSubspace F (Fin N → Fin m → F),
      (H : Set (Fin N → Fin m → F)).Nonempty ∧
      (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K ∧
      Module.finrank F H.direction = k - 1 ∧
      listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * ((K : ℝ) / ((m : ℝ) * N)))) ⊆
        (H : Set (Fin N → Fin m → F)) := by
  simp_rw [listDecodingBall_def, fractionalHammingDist_frs_eq, hammingDist_comm g]
  exact exists_affineSubspace_frsCode_list_subset_finrank_eq γ m N K k hk1 hkm hN hK hkK hinj g

end PrelimBridges

/-! ### 2. Section 4 Corollary: list size 2 at radius `(2 / 3) * (1 - (m / (m - 1)) * R)` -/

section Section4Corollary

/-- **Section 4 Corollary** (`main.tex`, Corollary at lines 80–94):
For an `m`-folded Reed–Solomon code (`m ≥ 2`, `N ≥ 1`, `K ≤ m * N`, injective evaluation powers)
of fractional rate `R = K / (m * N)`, every open list-decoding ball of radius
`(2 / 3) * (1 - (m / (m - 1)) * R)` around any `g : Fin N → Fin m → F` is finite and has
cardinality at most `2`. -/
theorem frsCode_listDecodingBall_two_thirds_finite_and_natCard_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K : ℕ) (hm : 2 ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    let L := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
      ((2 : ℝ) / 3 * (1 - (m : ℝ) / (m - 1) * R))
    L.Finite ∧ Nat.card ↥L ≤ 2 := by
  intro R L
  have hm1 : 1 ≤ m := by omega
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
    linarith
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) / (m - 1) := (one_le_div hm1_pos).mpr (by linarith)
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_le : R ≤ (m : ℝ) / (m - 1) * R := le_mul_of_one_le_left hR_nonneg hm_ge
  have hrad_le : (2 : ℝ) / 3 * (1 - (m : ℝ) / (m - 1) * R) ≤
      ((2 : ℕ) : ℝ) / (2 + 1) * (1 - R) := by
    norm_num
    linarith
  obtain ⟨H, _, hHC, hHdim, hHL⟩ :=
    guruswami_listDecodingBall_subset_affineSubspace γ m N K 2 (by omega) hm hN hK hinj g
  have hrad_eq :
      ((2 : ℕ) : ℝ) / (2 + 1) * (1 - (m : ℝ) / ((m : ℝ) - (2 : ℕ) + 1) * R) =
        (2 : ℝ) / 3 * (1 - (m : ℝ) / (m - 1) * R) := by
    ring
  have hHL' : L ⊆ (H : Set (Fin N → Fin m → F)) := by
    dsimp [L]
    rwa [← hrad_eq]
  let _ : NeZero N := ⟨by omega⟩
  have hΔ : ∀ h₁ ∈ frsCode γ m N K, ∀ h₂ ∈ frsCode γ m N K, h₁ ≠ h₂ →
      1 - R ≤ fractionalHammingDist h₁ h₂ := fun _ hh₁ _ hh₂ hne ↦
    (one_sub_rate_lt_fractionalHammingDist_frsCode hinj hm1 hN hh₁ hh₂ hne).le
  let L' := (H : Set (Fin N → Fin m → F)) ∩
    listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
      (((2 : ℕ) : ℝ) / (2 + 1) * (1 - R))
  have hLL' : L ⊆ L' := fun x hx ↦
    ⟨hHL' hx, listDecodingBall_mono (frsCode γ m N K : Set _) g hrad_le hx⟩
  have hL'_fin : L'.Finite :=
    finite_dim_affine_inter_listDecodingBall_all (frsCode γ m N K) (1 - R) hΔ
      H hHC (Module.finrank F H.direction) rfl g (k := 2) (by omega)
  have hL'_card : Nat.card ↥L' ≤ 2 := by
    have hcard := dim_affine_inter_listDecodingBall_le_of_finrank_le (frsCode γ m N K) (1 - R) hΔ
      H hHC (d := 1) le_rfl (by omega) g (k := 2) (by omega)
    dsimp [L']
    simpa using hcard
  have hL_fin : L.Finite := hL'_fin.subset hLL'
  let _ : Finite ↥L' := hL'_fin.to_subtype
  have hinj_inc : Function.Injective (fun x : ↥L ↦ (⟨x.1, hLL' x.2⟩ : ↥L')) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥L' ↦ (z : Fin N → Fin m → F)) h)
  exact ⟨hL_fin, (Nat.card_le_card_of_injective _ hinj_inc).trans hL'_card⟩

/-- **Section 4 Corollary** (`main.tex`, Corollary at lines 80–94, cardinality form):
For `m ≥ 2`, `N ≥ 1`, `K ≤ m * N`, and injective evaluation powers, every open list-decoding ball
of radius `(2 / 3) * (1 - (m / (m - 1)) * R)` (`R = K / (m * N)`) around any
`g : Fin N → Fin m → F` has cardinality at most `2`. -/
theorem frsCode_listDecodingBall_two_thirds_card_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K : ℕ) (hm : 2 ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
      ((2 : ℝ) / 3 * (1 - (m : ℝ) / (m - 1) * R))) ≤ 2 :=
  (frsCode_listDecodingBall_two_thirds_finite_and_natCard_le γ m N K hm hN hK hinj g).2

end Section4Corollary

/-! ### 3. Folded Wronskian, root multiplicity, rank deficit, bad blocks, and block fibers -/

section WronskianAndFibers

/-- **Folded Wronskian criterion for linear independence** (`\label{lem:wronskian}`, `main.tex`
lines 183–194): polynomials `p : Fin d → Polynomial.degreeLT F K` are `F`-linearly independent if
and only if `foldedWronskian γ (fun s ↦ (p s).1) ≠ 0`, provided `t ↦ γ ^ t` is injective on
`Fin K`. -/
theorem foldedWronskian_ne_zero_iff_linearIndependent
    {F : Type*} [Field F] (γ : F) {K d : ℕ}
    (hinj : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ))
    (p : Fin d → Polynomial.degreeLT F K) :
    foldedWronskian γ (fun s ↦ (p s).1) ≠ 0 ↔ LinearIndependent F p := by
  have hli : LinearIndependent F (fun s ↦ (p s).1) ↔ LinearIndependent F p :=
    (Polynomial.degreeLT F K).subtype.linearIndependent_iff (Submodule.ker_subtype _)
  rw [← hli]
  exact (linearIndependent_iff_foldedWronskian_ne_zero γ (fun s ↦ (p s).2) hinj).symm

/-- **Root multiplicity claim** (`\label{claim:root_with_mult}`, `main.tex` lines 213–215):
for `1 ≤ d ≤ m`, `K ≤ m * N`, injective `t ↦ γ ^ t` on `Fin (m * N)`, and linearly independent
`h : Fin d → F[X]` in `Polynomial.degreeLT F K`, each point `γ ^ (i * m + j)` (`i : Fin N`,
`j : Fin (m - d + 1)`) is a root of `foldedWronskian γ h` of multiplicity at least
`d - (blockEvalMatrix γ m N h i).rank`. -/
theorem le_rootMultiplicity_foldedWronskian
    {F : Type*} [Field F] (γ : F) (m N K : ℕ) {d : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (h : Fin d → F[X]) (hdeg : ∀ s, h s ∈ Polynomial.degreeLT F K)
    (hh : LinearIndependent F h) (i : Fin N) (j : Fin (m - d + 1)) :
    d - (blockEvalMatrix γ m N h i).rank ≤
      (foldedWronskian γ h).rootMultiplicity (γ ^ ((i : ℕ) * m + (j : ℕ))) := by
  have hinjK : Function.Injective fun t : Fin K ↦ γ ^ (t : ℕ) := fun t₁ t₂ ht ↦
    Fin.ext (Fin.mk.inj (hinj (by simpa using ht :
      γ ^ ((Fin.castLE hK t₁ : Fin (m * N)) : ℕ) =
      γ ^ ((Fin.castLE hK t₂ : Fin (m * N)) : ℕ))))
  have hw0 : foldedWronskian γ h ≠ 0 :=
    foldedWronskian_ne_zero_of_linearIndependent γ hh hdeg hinjK
  exact (Polynomial.le_rootMultiplicity_iff hw0).mpr
    (pow_sub_rank_dvd_foldedWronskian γ m N h hd hdm i j)

/-- **Guruswami–Kopparty subspace-design rank-deficit theorem** (`main.tex`, Theorem at lines
196–198): for `1 ≤ d ≤ m`, `K ≤ m * N`, injective evaluation powers, and `F`-linearly
independent `h : Fin d → F[X]` in `Polynomial.degreeLT F K`,
`∑ i : Fin N, (d - rank(A_i)) ≤ d * K / (m - d + 1)`. -/
theorem guruswamiKopparty_rankDeficit_le
    {F : Type*} [Field F] (γ : F) (m N K : ℕ) {d : ℕ}
    (hd : 1 ≤ d) (hdm : d ≤ m) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (h : Fin d → F[X]) (hdeg : ∀ s, h s ∈ Polynomial.degreeLT F K)
    (hh : LinearIndependent F h) :
    ∑ i : Fin N, ((d : ℝ) - (blockEvalMatrix γ m N h i).rank) ≤
      (d : ℝ) * K / (m - d + 1) :=
  sum_sub_rank_blockEvalMatrix_le_real γ m N K h hd hdm hK hinj hdeg hh

/-- **Bad-block fraction bound** (`main.tex` line 253, `b = |B| / N < R`):
if `1 ≤ d`, `1 ≤ m`, `1 ≤ N`, `t ↦ γ ^ t` is injective on `Fin (m * N)`, and `h : Fin d → F[X]`
is `F`-linearly independent in `Polynomial.degreeLT F K`, then the set `B` of blocks `i : Fin N`
where `blockEvalMatrix γ m N h i` has rank `0` satisfies `B.card * m < K` and hence
`(B.card : ℝ) / N < K / (m * N)`. -/
theorem badBlock_card_div_lt_rate
    {F : Type*} [Field F] (γ : F) (m N K : ℕ) {d : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hN : 1 ≤ N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (h : Fin d → F[X]) (hdeg : ∀ s, h s ∈ Polynomial.degreeLT F K)
    (hh : LinearIndependent F h) :
    let B := Finset.univ.filter fun i : Fin N ↦ (blockEvalMatrix γ m N h i).rank = 0
    B.card * m < K ∧ (B.card : ℝ) / N < (K : ℝ) / ((m : ℝ) * N) := by
  classical
  intro B
  let s₀ : Fin d := ⟨0, hd⟩
  let f₀ : Polynomial.degreeLT F K := ⟨h s₀, hdeg s₀⟩
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ hh.ne_zero s₀ (congrArg Subtype.val h0)
  have hroot := card_block_eq_zero_lt_of_frsEncode hinj hf₀_ne
  have hsub : B ⊆ Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f₀ i = 0 := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hmat0 : blockEvalMatrix γ m N h i = 0 := by
      have hrk0 : Module.finrank F (LinearMap.range (blockEvalMatrix γ m N h i).mulVecLin) = 0 :=
        hi.2
      have hbot : LinearMap.range (blockEvalMatrix γ m N h i).mulVecLin = ⊥ :=
        (Submodule.finrank_eq_zero.mp hrk0)
      ext j s
      have hcol : ((blockEvalMatrix γ m N h i).mulVecLin (Pi.single s 1)) j ∈
          ({0} : Set F) := by
        have hmem : (blockEvalMatrix γ m N h i).mulVecLin (Pi.single s 1) ∈
            LinearMap.range (blockEvalMatrix γ m N h i).mulVecLin :=
          LinearMap.mem_range_self _ _
        rw [hbot, Submodule.mem_bot] at hmem
        simp [hmem]
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hcol
    ext j
    have hij := congrFun (congrFun hmat0 j) s₀
    simpa [blockEvalMatrix_apply, frsEncode_apply, f₀] using hij
  have hcard_mul : B.card * m < K := by
    have hle : m * B.card ≤
        m * (Finset.univ.filter fun i : Fin N ↦ frsEncode γ m N f₀ i = 0).card :=
      Nat.mul_le_mul_left m (Finset.card_le_card hsub)
    linarith [hle, hroot]
  have hmN_pos : (0 : ℝ) < (m : ℝ) * N := by positivity
  have hdiv_lt : (B.card : ℝ) / N < (K : ℝ) / ((m : ℝ) * N) := by
    have hreal : ((B.card * m : ℕ) : ℝ) < (K : ℝ) := Nat.cast_lt.mpr hcard_mul
    rw [Nat.cast_mul] at hreal
    rw [div_lt_div_iff₀ (Nat.cast_pos.mpr hN) hmN_pos]
    calc (B.card : ℝ) * ((m : ℝ) * N)
        = (B.card : ℝ) * m * N := by ring
      _ < (K : ℝ) * N := mul_lt_mul_of_pos_right hreal (Nat.cast_pos.mpr hN)
  exact ⟨hcard_mul, hdiv_lt⟩

/-- Block-coordinate evaluation linear map `c ↦ c i`. -/
private def blockProjLinear (F : Type*) [Semiring F] (N m : ℕ) (i : Fin N) :
    (Fin N → Fin m → F) →ₗ[F] (Fin m → F) where
  toFun c := c i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Given a nonempty affine subspace `H ⊆ frsCode γ m N K` of direction dimension `d`, constructs
a linearly independent tuple `h : Fin d → F[X]` in `Polynomial.degreeLT F K` whose folded block
evaluation matrices `A_i` satisfy `rank(A_i) ≤ d` and govern the exact affine-subspace dimension
`d - rank(A_i)` of each nonempty block agreement slice `{c ∈ H | c i = g i}`. -/
private lemma exists_basis_and_blockSlice_finrank_eq
    {F : Type*} [Field F]
    (γ : F) (m N K d : ℕ) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (H : AffineSubspace F (Fin N → Fin m → F))
    (hHne : (H : Set (Fin N → Fin m → F)).Nonempty)
    (hHC : (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K)
    (hHdim : Module.finrank F H.direction = d)
    (g : Fin N → Fin m → F) :
    ∃ h : Fin d → F[X],
      (∀ s, h s ∈ Polynomial.degreeLT F K) ∧
      LinearIndependent F h ∧
      ∀ i : Fin N,
        (blockEvalMatrix γ m N h i).rank ≤ d ∧
        ((∃ c ∈ H, c i = g i) →
          ∃ H_i : AffineSubspace F (Fin N → Fin m → F),
            (H_i : Set (Fin N → Fin m → F)) = {c ∈ (H : Set (Fin N → Fin m → F)) | c i = g i} ∧
            (H_i : Set (Fin N → Fin m → F)).Nonempty ∧
            (H_i : Set (Fin N → Fin m → F)) ⊆ H ∧
            Module.finrank F H_i.direction = d - (blockEvalMatrix γ m N h i).rank) := by
  let φ : Polynomial.degreeLT F K →ₗ[F] (Fin N → Fin m → F) := frsEncodeDegreeLT γ m N K
  have hφ_inj : Function.Injective φ := injective_frsEncodeDegreeLT hinj hK
  have hdir_le_range : H.direction ≤ LinearMap.range φ := by
    intro v hv
    obtain ⟨c₀, hc₀⟩ := hHne
    have hvc₀ : v +ᵥ c₀ ∈ H := AffineSubspace.vadd_mem_of_mem_direction hv hc₀
    have h1 : v +ᵥ c₀ ∈ frsCode γ m N K := hHC hvc₀
    have h0 : c₀ ∈ frsCode γ m N K := hHC hc₀
    have hv_code : v ∈ frsCode γ m N K := by
      have hsub := (frsCode γ m N K).sub_mem h1 h0
      simpa [vsub_eq_sub] using hsub
    simpa [φ, frsCode_def] using hv_code
  let H_msg : AffineSubspace F (Polynomial.degreeLT F K) := H.comap φ.toAffineMap
  have hH_msg_ne : (H_msg : Set (Polynomial.degreeLT F K)).Nonempty := by
    obtain ⟨c₀, hc₀⟩ := hHne
    have hc₀_range : c₀ ∈ LinearMap.range φ := by
      simpa [φ, frsCode_def] using hHC hc₀
    obtain ⟨f₀, hf₀⟩ := hc₀_range
    refine ⟨f₀, ?_⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_comap, LinearMap.coe_toAffineMap, hf₀]
    exact hc₀
  have hmem_Hmsg_dir : ∀ v : Polynomial.degreeLT F K,
      v ∈ H_msg.direction ↔ φ v ∈ H.direction := by
    intro v
    rw [AffineSubspace.mem_direction_iff_eq_vsub hH_msg_ne]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      rw [vsub_eq_sub, map_sub, ← vsub_eq_sub]
      exact AffineSubspace.vsub_mem_direction hx hy
    · intro hφv
      obtain ⟨f₀, hf₀⟩ := hH_msg_ne
      refine ⟨f₀ + v, ?_, f₀, hf₀, (add_sub_cancel_left f₀ v).symm⟩
      change f₀ + v ∈ H.comap φ.toAffineMap
      rw [AffineSubspace.mem_comap, LinearMap.coe_toAffineMap, map_add]
      have hf₀H : φ f₀ ∈ H := hf₀
      simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hφv hf₀H
  let toDir : H_msg.direction → H.direction :=
    fun v ↦ ⟨φ (v : Polynomial.degreeLT F K), (hmem_Hmsg_dir _).mp v.2⟩
  let invDir : H.direction → H_msg.direction := fun w ↦
    ⟨(hdir_le_range w.2).choose,
      (hmem_Hmsg_dir _).mpr ((hdir_le_range w.2).choose_spec.symm ▸ w.2)⟩
  let e_dir : H_msg.direction ≃ₗ[F] H.direction :=
    { toFun := toDir
      invFun := invDir
      left_inv := fun v ↦ by
        ext1
        exact hφ_inj (hdir_le_range ((hmem_Hmsg_dir _).mp v.2)).choose_spec
      right_inv := fun w ↦ by
        ext1
        exact (hdir_le_range w.2).choose_spec
      map_add' := fun v₁ v₂ ↦ by ext1; exact map_add φ _ _
      map_smul' := fun a v ↦ by ext1; exact map_smul φ a _ }
  have hfin_H : FiniteDimensional F H.direction :=
    Submodule.finiteDimensional_of_le (le_top : H.direction ≤ ⊤)
  have hfin_msg : FiniteDimensional F H_msg.direction := Module.Finite.equiv e_dir.symm
  have hH_msg_dim : Module.finrank F H_msg.direction = d := by
    rw [e_dir.finrank_eq, hHdim]
  let b_msg : Module.Basis (Fin d) F H_msg.direction :=
    Module.finBasisOfFinrankEq F H_msg.direction hH_msg_dim
  let h : Fin d → F[X] := fun s ↦ (b_msg s : Polynomial.degreeLT F K).1
  refine ⟨h, fun s ↦ (b_msg s).1.2, ?_, fun i ↦ ?_⟩
  · have h1 : LinearIndependent F (fun s ↦ (b_msg s : Polynomial.degreeLT F K)) :=
      b_msg.linearIndependent.map' H_msg.direction.subtype (Submodule.ker_subtype _)
    exact h1.map' (Polynomial.degreeLT F K).subtype (Submodule.ker_subtype _)
  · let A_i := blockEvalMatrix γ m N h i
    let π_i := blockProjLinear F N m i
    let ψ : H.direction →ₗ[F] (Fin m → F) := π_i.comp H.direction.subtype
    let b_H : Module.Basis (Fin d) F H.direction := b_msg.map e_dir
    have hcomp_eq : ψ.comp b_H.equivFun.symm.toLinearMap = A_i.mulVecLin := by
      ext x j
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        Module.Basis.equivFun_symm_apply, map_sum, map_smul, ψ, π_i, blockProjLinear,
        LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_subtype, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, b_H, Module.Basis.map_apply, e_dir,
        LinearEquiv.coe_mk, toDir, φ, frsEncodeDegreeLT_apply, h, Matrix.mulVecLin_apply,
        Matrix.mulVec, dotProduct, A_i, blockEvalMatrix_apply]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    have hrange_eq : LinearMap.range ψ = LinearMap.range A_i.mulVecLin := by
      rw [← hcomp_eq]
      ext y
      simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨b_H.equivFun v, by simp⟩
      · rintro ⟨x, rfl⟩
        exact ⟨b_H.equivFun.symm x, rfl⟩
    have hrk_range : Module.finrank F (LinearMap.range ψ) = (blockEvalMatrix γ m N h i).rank := by
      rw [hrange_eq, Matrix.rank]
    have hrk_null : Module.finrank F (LinearMap.range ψ) +
        Module.finrank F (LinearMap.ker ψ) = Module.finrank F H.direction :=
      LinearMap.finrank_range_add_finrank_ker ψ
    have hdimH : Module.finrank F H.direction = d := hHdim
    have hrk_le : (blockEvalMatrix γ m N h i).rank ≤ d := by omega
    refine ⟨hrk_le, ?_⟩
    rintro ⟨c₀, hc₀, hc₀i⟩
    let H_i : AffineSubspace F (Fin N → Fin m → F) :=
      AffineSubspace.mk' c₀ (H.direction ⊓ LinearMap.ker π_i)
    refine ⟨H_i, ?_, AffineSubspace.mk'_nonempty c₀ _, fun c hc ↦ ?_, ?_⟩
    · ext c
      simp only [SetLike.mem_coe, H_i, AffineSubspace.mem_mk', Submodule.mem_inf,
        LinearMap.mem_ker, π_i, blockProjLinear, LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · rintro ⟨hcdir, hci⟩
        have hcH : c ∈ H := by
          have hv := AffineSubspace.vadd_mem_of_mem_direction hcdir hc₀
          rwa [vsub_vadd] at hv
        exact ⟨hcH, by simpa [vsub_eq_sub, sub_eq_zero, hc₀i] using hci⟩
      · rintro ⟨hcH, hci⟩
        exact ⟨AffineSubspace.vsub_mem_direction hcH hc₀, by
          simp [vsub_eq_sub, hci, hc₀i]⟩
    · have hv := AffineSubspace.vadd_mem_of_mem_direction (AffineSubspace.mem_mk'.mp hc).1 hc₀
      rwa [vsub_vadd] at hv
    · rw [AffineSubspace.direction_mk']
      have hmap : (LinearMap.ker ψ).map H.direction.subtype =
          H.direction ⊓ LinearMap.ker π_i := by
        ext x
        simp only [ψ, Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply,
          Submodule.coe_subtype, Subtype.exists, exists_and_right, exists_eq_right, exists_prop,
          Submodule.mem_inf]
      have hker_eq : Module.finrank F (H.direction ⊓ LinearMap.ker π_i :
          Submodule F (Fin N → Fin m → F)) = Module.finrank F (LinearMap.ker ψ) := by
        rw [← hmap]
        exact (Submodule.equivMapOfInjective H.direction.subtype Subtype.val_injective
          (LinearMap.ker ψ)).symm.finrank_eq
      omega

end WronskianAndFibers

/-! ### 4. Main inductive theorem and main corollary -/

section MainTheorems

/-- Combined finiteness and inductive affine-subspace list-size bound:
for `d < k ≤ m`, `1 ≤ N`, `K ≤ m * N`, and injective evaluation powers, any `d`-dimensional
affine subspace `H ⊆ frsCode γ m N K` intersects the open list-decoding ball of radius
`(k / (k + 1)) * (1 - (m / (m - k + 1)) * (K / (m * N)))` in a finite set of cardinality at
most `(k - 1) * d + 1`. -/
private lemma finite_and_natCard_affine_inter_listDecodingBall_frsCode_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    ∀ (d : ℕ), d < k →
      ∀ (H : AffineSubspace F (Fin N → Fin m → F)),
        (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K →
        Module.finrank F H.direction = d →
        let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
        let η : ℝ := (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R)
        let L := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g η
        ((H : Set (Fin N → Fin m → F)) ∩ L).Finite ∧
          Nat.card ↥((H : Set (Fin N → Fin m → F)) ∩ L) ≤ (k - 1) * d + 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hdk H hHC hHdim R η L
    have hm1 : 1 ≤ m := by omega
    have hmk1_pos : (0 : ℝ) < (m : ℝ) - k + 1 := by
      have : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
      linarith
    have hm_ge_frac : (1 : ℝ) ≤ (m : ℝ) / (m - k + 1) := by
      rw [one_le_div hmk1_pos]
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      linarith
    have hR_nonneg : 0 ≤ R := by positivity
    have hR_le_MR : R ≤ (m : ℝ) / (m - k + 1) * R := le_mul_of_one_le_left hR_nonneg hm_ge_frac
    have hη_le : η ≤ (k : ℝ) / (k + 1) * (1 - R) := by
      dsimp [η]
      have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
      exact mul_le_mul_of_nonneg_left (sub_le_sub_left hR_le_MR 1) hk_nonneg
    let _ : NeZero N := ⟨by omega⟩
    have hΔ : ∀ h₁ ∈ frsCode γ m N K, ∀ h₂ ∈ frsCode γ m N K, h₁ ≠ h₂ →
        1 - R ≤ fractionalHammingDist h₁ h₂ := fun _ hh₁ _ hh₂ hne ↦
      (one_sub_rate_lt_fractionalHammingDist_frsCode hinj hm1 hN hh₁ hh₂ hne).le
    have hHL_fin : ((H : Set (Fin N → Fin m → F)) ∩ L).Finite := by
      have hsub : (H : Set (Fin N → Fin m → F)) ∩ L ⊆
          (H : Set (Fin N → Fin m → F)) ∩
            listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
              ((k : ℝ) / (k + 1) * (1 - R)) :=
        Set.inter_subset_inter_right _ (listDecodingBall_mono (frsCode γ m N K : Set _) g hη_le)
      exact (finite_dim_affine_inter_listDecodingBall_all (frsCode γ m N K) (1 - R) hΔ
        H hHC d hHdim g hk1).subset hsub
    refine ⟨hHL_fin, ?_⟩
    by_cases hη_nonpos : η ≤ 0
    · dsimp [L]
      rw [listDecodingBall_eq_empty_of_le_zero (frsCode γ m N K : Set _) g hη_nonpos,
        Set.inter_empty]
      simp
    · push Not at hη_nonpos
      by_cases hHne : ¬ (H : Set (Fin N → Fin m → F)).Nonempty
      · rw [Set.not_nonempty_iff_eq_empty.mp hHne, Set.empty_inter]
        simp
      · push Not at hHne
        rcases Nat.lt_trichotomy d 1 with hd0 | rfl | hd2
        · obtain rfl : d = 0 := by omega
          have hH_sub : (H : Set (Fin N → Fin m → F)).Subsingleton :=
            AffineSubspace.direction_eq_bot_iff.mp (Submodule.finrank_eq_zero.mp hHdim)
          have hInt_sub : ((H : Set (Fin N → Fin m → F)) ∩ L).Subsingleton :=
            Set.Subsingleton.anti hH_sub Set.inter_subset_left
          let _ : Finite ↥((H : Set (Fin N → Fin m → F)) ∩ L) := hHL_fin.to_subtype
          exact (Finite.card_le_one_iff_subsingleton.mpr hInt_sub.coe_sort).trans (by omega)
        · let L' := (H : Set (Fin N → Fin m → F)) ∩
            listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
              ((k : ℝ) / (k + 1) * (1 - R))
          have hsub : (H : Set (Fin N → Fin m → F)) ∩ L ⊆ L' :=
            Set.inter_subset_inter_right _ (listDecodingBall_mono (frsCode γ m N K : Set _) g hη_le)
          have hL'_fin : L'.Finite :=
            finite_dim_affine_inter_listDecodingBall_all (frsCode γ m N K) (1 - R) hΔ
              H hHC 1 hHdim g hk1
          have hL'_card : Nat.card ↥L' ≤ k :=
            dimOne_affine_inter_listDecodingBall_le (frsCode γ m N K) (1 - R) hΔ H hHC hHdim g hk1
          let _ : Finite ↥L' := hL'_fin.to_subtype
          have hinj_inc : Function.Injective
              (fun x : ↥((H : Set (Fin N → Fin m → F)) ∩ L) ↦ (⟨x.1, hsub x.2⟩ : ↥L')) :=
            fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥L' ↦ (z : Fin N → Fin m → F)) h)
          have hcard_le : Nat.card ↥((H : Set (Fin N → Fin m → F)) ∩ L) ≤ k :=
            (Nat.card_le_card_of_injective _ hinj_inc).trans hL'_card
          have hk_eq : k = (k - 1) * 1 + 1 := by omega
          omega
        · have hd1 : 1 ≤ d := by omega
          have hdm : d ≤ m := by omega
          obtain ⟨h, hdeg, hli, hslice⟩ :=
            exists_basis_and_blockSlice_finrank_eq γ m N K d hK hinj H hHne hHC hHdim g
          let HgFin : Finset (Fin N → Fin m → F) := hHL_fin.toFinset
          have hHg_eq : Nat.card ↥((H : Set (Fin N → Fin m → F)) ∩ L) = HgFin.card := by
            rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hHL_fin]
          rw [hHg_eq]
          by_cases hHg_empty : ¬ HgFin.Nonempty
          · rw [Finset.not_nonempty_iff_eq_empty.mp hHg_empty, Finset.card_empty]
            exact Nat.zero_le _
          · push Not at hHg_empty
            let agree : (Fin N → Fin m → F) → Finset (Fin N) :=
              fun x ↦ Finset.univ.filter fun i : Fin N ↦ x i = g i
            have hagree_dist : ∀ x, (agree x).card + hammingDist x g = N := by
              intro x
              have hpart := (Finset.univ : Finset (Fin N)).card_filter_add_card_filter_not
                (fun i : Fin N ↦ x i = g i)
              rw [Finset.card_univ, Fintype.card_fin] at hpart
              exact hpart
            have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
            have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
            let M_R : ℝ := (m : ℝ) / (m - k + 1) * R
            have hterm_lt : ∀ x ∈ HgFin,
                ((1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R) * N <
                  ((agree x).card : ℝ) := by
              intro x hx
              rw [Set.Finite.mem_toFinset] at hx
              have hx_dist : (hammingDist x g : ℝ) / N < η := by
                have hxL := hx.2
                rw [mem_listDecodingBall, fractionalHammingDist_frs_eq, hammingDist_comm] at hxL
                exact hxL.2
              have hagree_eq : ((agree x).card : ℝ) = (N : ℝ) - (hammingDist x g : ℝ) := by
                have hnat : (agree x).card = N - hammingDist x g := by
                  have := hagree_dist x
                  omega
                have hleN : hammingDist x g ≤ N := by
                  have := hagree_dist x
                  omega
                rw [hnat, Nat.cast_sub hleN]
              have hdist_mul : (hammingDist x g : ℝ) < η * N := (div_lt_iff₀ hN_pos).mp hx_dist
              rw [hagree_eq]
              have hid : (N : ℝ) - η * N =
                  ((1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R) * N := by
                dsimp [η, M_R]
                field_simp [hk1_pos.ne']
                ring
              linarith
            have hsum_agree_lt :
                ((1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R) * N * (HgFin.card : ℝ) <
                  ∑ x ∈ HgFin, ((agree x).card : ℝ) := by
              calc ((1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R) * N * (HgFin.card : ℝ)
                  = ∑ _x ∈ HgFin,
                      (((1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R) * N) := by
                      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
                _ < ∑ x ∈ HgFin, ((agree x).card : ℝ) :=
                      Finset.sum_lt_sum_of_nonempty hHg_empty hterm_lt
            let r : Fin N → ℕ := fun i ↦ (blockEvalMatrix γ m N h i).rank
            let B : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ r i = 0
            let Bc : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ ¬ r i = 0
            have hgood_bound : ∀ i : Fin N, i ∉ B →
                (HgFin.filter fun x ↦ x i = g i).card ≤ (k - 1) * (d - r i) + 1 := by
              intro i hiB
              have hri_pos : 0 < r i := by
                by_contra h0
                exact hiB (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              have hri_le : r i ≤ d := (hslice i).1
              by_cases hex : ∃ c ∈ H, c i = g i
              · obtain ⟨H_i, hH_i_eq, _, hH_i_sub, hH_i_dim⟩ := (hslice i).2 hex
                have hH_i_code : (H_i : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K :=
                  Set.Subset.trans hH_i_sub hHC
                obtain ⟨hSlice_fin, hSlice_card⟩ :=
                  ih (d - r i) (by omega) (by omega) H_i hH_i_code hH_i_dim
                have hfilt_eq : (HgFin.filter fun x ↦ x i = g i) = hSlice_fin.toFinset := by
                  ext x
                  simp only [Finset.mem_filter, Set.Finite.mem_toFinset, HgFin, hH_i_eq,
                    Set.mem_inter_iff, Set.mem_sep_iff]
                  tauto
                rw [hfilt_eq, ← Set.ncard_eq_toFinset_card _ hSlice_fin,
                  ← Nat.card_coe_set_eq]
                exact hSlice_card
              · have hfilt_empty : (HgFin.filter fun x ↦ x i = g i) = ∅ := by
                  rw [Finset.filter_eq_empty_iff]
                  intro x hx hxi
                  rw [Set.Finite.mem_toFinset] at hx
                  exact hex ⟨x, hx.1, hxi⟩
                rw [hfilt_empty, Finset.card_empty]
                exact Nat.zero_le _
            have hdouble : ∑ x ∈ HgFin, (agree x).card =
                ∑ i : Fin N, (HgFin.filter fun x ↦ x i = g i).card := by
              simp only [agree, Finset.card_filter]
              exact Finset.sum_comm
            have hpart_sum :
                (∑ i ∈ B, (HgFin.filter fun x ↦ x i = g i).card) +
                  (∑ i ∈ Bc, (HgFin.filter fun x ↦ x i = g i).card) =
                ∑ x ∈ HgFin, (agree x).card := by
              rw [hdouble]
              simpa [B, Bc] using (Finset.univ : Finset (Fin N)).sum_filter_add_sum_filter_not
                (fun i ↦ r i = 0) (fun i ↦ (HgFin.filter fun x ↦ x i = g i).card)
            have hBc_card : Bc.card = N - B.card := by
              have hp := (Finset.univ : Finset (Fin N)).card_filter_add_card_filter_not
                (fun i ↦ r i = 0)
              rw [Finset.card_univ, Fintype.card_fin] at hp
              change B.card + Bc.card = N at hp
              omega
            have hsum_nat_le : ∑ x ∈ HgFin, (agree x).card ≤
                B.card * HgFin.card + (N - B.card) +
                  (k - 1) * ∑ i ∈ Bc, (d - r i) := by
              have hB_le : ∑ i ∈ B, (HgFin.filter fun x ↦ x i = g i).card ≤
                  B.card * HgFin.card := by
                calc ∑ i ∈ B, (HgFin.filter fun x ↦ x i = g i).card
                    ≤ ∑ _i ∈ B, HgFin.card :=
                        Finset.sum_le_sum fun _ _ ↦ Finset.card_filter_le _ _
                  _ = B.card * HgFin.card := by rw [Finset.sum_const, smul_eq_mul]
              have hBc_le :
                  ∑ i ∈ Bc, (HgFin.filter fun x ↦ x i = g i).card ≤
                    (N - B.card) + (k - 1) * ∑ i ∈ Bc, (d - r i) := by
                calc ∑ i ∈ Bc, (HgFin.filter fun x ↦ x i = g i).card
                    ≤ ∑ i ∈ Bc, ((k - 1) * (d - r i) + 1) := by
                        refine Finset.sum_le_sum fun i hi ↦ hgood_bound i ?_
                        intro hiB
                        exact (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hiB).2
                  _ = (∑ i ∈ Bc, (k - 1) * (d - r i)) + Bc.card := by
                        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
                  _ = (N - B.card) + (k - 1) * ∑ i ∈ Bc, (d - r i) := by
                        rw [hBc_card, ← Finset.mul_sum, add_comm]
              calc ∑ x ∈ HgFin, (agree x).card
                  = (∑ i ∈ B, (HgFin.filter fun x ↦ x i = g i).card) +
                      (∑ i ∈ Bc, (HgFin.filter fun x ↦ x i = g i).card) := hpart_sum.symm
                _ ≤ B.card * HgFin.card + ((N - B.card) + (k - 1) * ∑ i ∈ Bc, (d - r i)) :=
                    Nat.add_le_add hB_le hBc_le
                _ = B.card * HgFin.card + (N - B.card) + (k - 1) * ∑ i ∈ Bc, (d - r i) := by
                    ring
            have hgk_nat : (m - d + 1) * ∑ i : Fin N, (d - r i) ≤ d * K :=
              sum_sub_rank_blockEvalMatrix_le γ m N K h hd1 hdm hK hinj hdeg hli
            have hsplit_def : ∑ i : Fin N, (d - r i) =
                B.card * d + ∑ i ∈ Bc, (d - r i) := by
              rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
                (fun i ↦ r i = 0)]
              congr 1
              calc ∑ i ∈ B, (d - r i)
                  = ∑ _i ∈ B, d := Finset.sum_congr rfl fun i hi ↦ by
                      rw [(Finset.mem_filter.mp hi).2, Nat.sub_zero]
                _ = B.card * d := by rw [Finset.sum_const, smul_eq_mul]
            have hBc_def_real :
                (∑ i ∈ Bc, ((d - r i : ℕ) : ℝ)) ≤ (d : ℝ) * (M_R * N - B.card) := by
              have hcast_split :
                  (B.card : ℝ) * d + ∑ i ∈ Bc, ((d - r i : ℕ) : ℝ) =
                    ((∑ i : Fin N, (d - r i) : ℕ) : ℝ) := by
                rw [hsplit_def]
                push_cast
                rfl
              have hgk_real : ((m - d + 1 : ℕ) : ℝ) *
                  ((∑ i : Fin N, (d - r i) : ℕ) : ℝ) ≤ (d : ℝ) * K := by
                exact_mod_cast hgk_nat
              have hmd1_pos : (0 : ℝ) < (m - d + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
              have hsum_all_le : ((∑ i : Fin N, (d - r i) : ℕ) : ℝ) ≤
                  (d : ℝ) * K / (m - d + 1 : ℕ) :=
                (le_div_iff₀' hmd1_pos).mpr hgk_real
              have hden_le : ((m - k + 1 : ℕ) : ℝ) ≤ ((m - d + 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : m - k + 1 ≤ m - d + 1)
              have hden_k_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) :=
                Nat.cast_pos.mpr (Nat.succ_pos _)
              have hdiv_le : (d : ℝ) * K / ((m - d + 1 : ℕ) : ℝ) ≤
                  (d : ℝ) * K / ((m - k + 1 : ℕ) : ℝ) :=
                div_le_div_of_nonneg_left (by positivity) hden_k_pos hden_le
              have hden_k_eq : (((m - k + 1 : ℕ) : ℝ)) = (m : ℝ) - k + 1 := by
                rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
              have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
              have hMR_eq : (d : ℝ) * K / ((m : ℝ) - k + 1) = (d : ℝ) * (M_R * N) := by
                dsimp [M_R, R]
                field_simp [hmk1_pos.ne', hm_ne, hN_ne]
              linarith [hsum_all_le.trans (hdiv_le.trans_eq (hden_k_eq ▸ hMR_eq))]
            have hB_le_N : B.card ≤ N := by
              simpa using Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i ↦ r i = 0)
            have hsum_upper_real :
                ∑ x ∈ HgFin, ((agree x).card : ℝ) ≤
                  (B.card : ℝ) * HgFin.card + ((N : ℝ) - B.card) +
                    ((k : ℝ) - 1) * d * (M_R * N - B.card) := by
              have hcast1 : ∑ x ∈ HgFin, ((agree x).card : ℝ) ≤
                  (B.card : ℝ) * HgFin.card + ((N : ℝ) - B.card) +
                    ((k : ℝ) - 1) * ∑ i ∈ Bc, ((d - r i : ℕ) : ℝ) := by
                have hnat_r : ((∑ x ∈ HgFin, (agree x).card : ℕ) : ℝ) ≤
                    ((B.card * HgFin.card + (N - B.card) +
                      (k - 1) * ∑ i ∈ Bc, (d - r i) : ℕ) : ℝ) := by
                  exact_mod_cast hsum_nat_le
                rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_sub hB_le_N,
                  Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one] at hnat_r
                simpa using hnat_r
              have hk1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
                have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
                linarith
              have hmul_le : ((k : ℝ) - 1) * ∑ i ∈ Bc, ((d - r i : ℕ) : ℝ) ≤
                  ((k : ℝ) - 1) * ((d : ℝ) * (M_R * N - B.card)) :=
                mul_le_mul_of_nonneg_left hBc_def_real hk1_nonneg
              linarith
            have hcomb_lt := lt_of_lt_of_le hsum_agree_lt hsum_upper_real
            have hMR_lt_one : M_R < 1 := by
              have hk_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := by positivity
              have hsub_pos : 0 < 1 - M_R := by
                by_contra hle
                push Not at hle
                have hη_le0 : η ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk_pos.le hle
                exact hη_nonpos.not_ge hη_le0
              linarith
            have hB_lt_MRN : (B.card : ℝ) < M_R * N := by
              have hbad := (badBlock_card_div_lt_rate γ m N K hd1 hm1 hN hinj h hdeg hli).2
              have hB_lt_RN : (B.card : ℝ) < R * N := (div_lt_iff₀ hN_pos).mp hbad
              have hRN_le : R * N ≤ M_R * N := mul_le_mul_of_nonneg_right hR_le_MR hN_pos.le
              linarith
            let D_N : ℝ := ((1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R) * N - B.card
            have hDN_pos : 0 < D_N := by
              have h1 : (1 : ℝ) / (k + 1) + (k : ℝ) / (k + 1) * M_R =
                  M_R + (1 - M_R) / (k + 1) := by
                field_simp [hk1_pos.ne']
                ring
              have h2 : 0 < (1 - M_R) / (k + 1) * N := by positivity
              dsimp [D_N]
              rw [h1, add_mul]
              linarith
            have hDN_mul_lt : D_N * (HgFin.card : ℝ) <
                (N : ℝ) - B.card + ((k : ℝ) - 1) * d * (M_R * N - B.card) := by
              dsimp [D_N]
              linarith
            have hkd_ge : k ≤ (k - 1) * d := by
              have h1 : 2 ≤ k - 1 := by omega
              have h2 : k = (k - 1) + 1 := by omega
              nlinarith
            have hkd_real : (0 : ℝ) ≤ ((k : ℝ) - 1) * d - k := by
              have hcast : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * d := by exact_mod_cast hkd_ge
              rw [Nat.cast_sub hk1, Nat.cast_one] at hcast
              linarith
            have hdiff_nonneg : 0 ≤
                D_N * (((k : ℝ) - 1) * d + 1) -
                  ((N : ℝ) - B.card + ((k : ℝ) - 1) * d * (M_R * N - B.card)) := by
              have hid :
                  D_N * (((k : ℝ) - 1) * d + 1) -
                    ((N : ℝ) - B.card + ((k : ℝ) - 1) * d * (M_R * N - B.card)) =
                  (((k : ℝ) - 1) * d - k) / (k + 1) * (1 - M_R) * N := by
                dsimp [D_N]
                field_simp [hk1_pos.ne']
                ring
              rw [hid]
              have h1MR : 0 < 1 - M_R := by linarith
              positivity
            have hlt_bound : D_N * (HgFin.card : ℝ) < D_N * (((k : ℝ) - 1) * d + 1) := by
              linarith
            have hcard_lt_real : (HgFin.card : ℝ) < ((k : ℝ) - 1) * d + 1 :=
              lt_of_mul_lt_mul_left hlt_bound hDN_pos.le
            have hcard_lt_nat : HgFin.card < (k - 1) * d + 1 := by
              have hcast_bound : (((k - 1) * d + 1 : ℕ) : ℝ) = ((k : ℝ) - 1) * d + 1 := by
                rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hk1, Nat.cast_one]
              rw [← hcast_bound] at hcard_lt_real
              exact_mod_cast hcard_lt_real
            omega

/-- **Main Inductive Theorem** (`\label{thm:folded_main}`, `main.tex` lines 238–286):
Let `frsCode γ m N K` be an `m`-folded Reed–Solomon code (`1 ≤ N`, `K ≤ m * N`, injective
evaluation powers) of fractional rate `R = K / (m * N)`. Suppose `d < k ≤ m`. Then for any
received word `g : Fin N → Fin m → F` and every `d`-dimensional affine subspace
`H ⊆ frsCode γ m N K`, `Nat.card ↥((H : Set _) ∩ listDecodingBall (frsCode γ m N K : Set _) g η)`
is at most `(k - 1) * d + 1` for `η = (k / (k + 1)) * (1 - (m / (m - k + 1)) * R)`. -/
theorem affine_inter_listDecodingBall_frsCode_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K d k : ℕ) (hdk : d < k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F)
    (H : AffineSubspace F (Fin N → Fin m → F))
    (hHC : (H : Set (Fin N → Fin m → F)) ⊆ frsCode γ m N K)
    (hHdim : Module.finrank F H.direction = d) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    Nat.card ↥((H : Set (Fin N → Fin m → F)) ∩
      listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
        ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R))) ≤
      (k - 1) * d + 1 :=
  (finite_and_natCard_affine_inter_listDecodingBall_frsCode_le
    γ m N K k (by omega) hkm hN hK hinj g d hdk H hHC hHdim).2

/-- **Main List-Size Theorem / Corollary** (`\label{thm:folded_rs}`, `overview.tex` lines 64–70
and `main.tex` lines 291–305):
For an `m`-folded Reed–Solomon code `frsCode γ m N K` (`1 ≤ k ≤ m`, `1 ≤ N`, `K ≤ m * N`,
injective evaluation powers) of fractional rate `R = K / (m * N)`, every open list-decoding ball
of radius `(k / (k + 1)) * (1 - (m / (m - k + 1)) * R)` around any `g : Fin N → Fin m → F` is
finite and has cardinality at most `(k - 1) ^ 2 + 1`. -/
theorem frsCode_listDecodingBall_finite_and_natCard_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    let L := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
      ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R))
    L.Finite ∧ Nat.card ↥L ≤ (k - 1) ^ 2 + 1 := by
  intro R L
  obtain ⟨H, _, hHC, hHdim, hHL⟩ :=
    guruswami_listDecodingBall_subset_affineSubspace γ m N K k hk1 hkm hN hK hinj g
  have hHL' : L ⊆ (H : Set (Fin N → Fin m → F)) := hHL
  have hInt_eq : (H : Set (Fin N → Fin m → F)) ∩ L = L := Set.inter_eq_right.mpr hHL'
  obtain ⟨hfin, hcard⟩ :=
    finite_and_natCard_affine_inter_listDecodingBall_frsCode_le
      γ m N K k hk1 hkm hN hK hinj g (Module.finrank F H.direction) (by omega) H hHC rfl
  rw [hInt_eq] at hfin hcard
  have hsq : (k - 1) * Module.finrank F H.direction + 1 ≤ (k - 1) ^ 2 + 1 := by
    rw [sq]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left (k - 1) hHdim) 1
  exact ⟨hfin, hcard.trans hsq⟩

/-- **Main List-Size Theorem / Corollary** (`\label{thm:folded_rs}`, `overview.tex` lines 64–70
and `main.tex` lines 291–305):
For an `m`-folded Reed–Solomon code `frsCode γ m N K` (`1 ≤ k ≤ m`, `1 ≤ N`, `K ≤ m * N`,
injective evaluation powers) of fractional rate `R = K / (m * N)` and any received word
`g : Fin N → Fin m → F`, `Nat.card ↥(listDecodingBall (frsCode γ m N K : Set _) g η)` is at
most `(k - 1) ^ 2 + 1` for `η = (k / (k + 1)) * (1 - (m / (m - k + 1)) * R)`. -/
theorem frsCode_listDecodingBall_card_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (g : Fin N → Fin m → F) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
      ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R))) ≤ (k - 1) ^ 2 + 1 :=
  (frsCode_listDecodingBall_finite_and_natCard_le γ m N K k hk1 hkm hN hK hinj g).2

end MainTheorems

/-! ### 5. Fixed-`k` and capacity-achieving corollaries & explicit `ZMod p` constructions -/

section CapacityAndExplicit

/-- **Fixed-`k` radius `(k / (k + 1)) * (1 - R - ε)` list-size bound** (`overview.tex` line 71):
whenever `(k - 1) * R ≤ ε * (m - k + 1)` (`1 ≤ k ≤ m`), the list size at open radius
`(k / (k + 1)) * (1 - R - ε)` is at most `(k - 1) ^ 2 + 1`. -/
theorem frsCode_listDecodingBall_sub_eps_card_le
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (ε : ℝ)
    (hε : ((k : ℝ) - 1) * ((K : ℝ) / ((m : ℝ) * N)) ≤ ε * ((m : ℝ) - k + 1))
    (g : Fin N → Fin m → F) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
      ((k : ℝ) / (k + 1) * (1 - R - ε))) ≤ (k - 1) ^ 2 + 1 := by
  intro R
  have hmk1_pos : (0 : ℝ) < (m : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
    linarith
  have hm_frac_le : (m : ℝ) / (m - k + 1) * R ≤ R + ε := by
    have hdiv : ((k : ℝ) - 1) * R / (m - k + 1) ≤ ε := (div_le_iff₀ hmk1_pos).mpr hε
    have hid : (m : ℝ) / (m - k + 1) * R = R + ((k : ℝ) - 1) * R / (m - k + 1) := by
      field_simp [hmk1_pos.ne']
      ring
    linarith
  have hrad_le : (k : ℝ) / (k + 1) * (1 - R - ε) ≤
      (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R) := by
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) / ((k : ℝ) + 1) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) hk_nonneg
  obtain ⟨hfin, hcard⟩ :=
    frsCode_listDecodingBall_finite_and_natCard_le γ m N K k hk1 hkm hN hK hinj g
  let L_hi := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
    ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R))
  let L_lo := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
    ((k : ℝ) / (k + 1) * (1 - R - ε))
  have hsub : L_lo ⊆ L_hi := listDecodingBall_mono (frsCode γ m N K : Set _) g hrad_le
  let _ : Finite ↥L_hi := hfin.to_subtype
  have hinj_inc : Function.Injective (fun x : ↥L_lo ↦ (⟨x.1, hsub x.2⟩ : ↥L_hi)) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥L_hi ↦ (z : Fin N → Fin m → F)) h)
  exact (Nat.card_le_card_of_injective _ hinj_inc).trans hcard

/-- **Capacity-achieving radius `1 - R - ε` list-size bound** (`main.tex` line 33, `overview.tex`
line 46): for `0 < ε`, `2 / ε ≤ k < 2 / ε + 1`, and `(k - 1) / (m - k + 1) ≤ ε / 2`
(`1 ≤ k ≤ m`), the list size at radius `1 - R - ε` is at most `(k - 1) ^ 2 + 1` and strictly
less than `4 / ε ^ 2 + 1`. -/
theorem frsCode_listDecodingBall_capacity_card_lt
    {F : Type*} [Field F] [DecidableEq F]
    (γ : F) (m N K k : ℕ) (hk1 : 1 ≤ k) (hkm : k ≤ m) (hN : 1 ≤ N) (hK : K ≤ m * N)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    {ε : ℝ} (hε : 0 < ε)
    (hk_lo : 2 / ε ≤ k) (hk_hi : (k : ℝ) < 2 / ε + 1)
    (hm_cond : ((k : ℝ) - 1) / (m - k + 1) ≤ ε / 2)
    (g : Fin N → Fin m → F) :
    let R : ℝ := (K : ℝ) / ((m : ℝ) * N)
    Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g (1 - R - ε)) ≤
        (k - 1) ^ 2 + 1 ∧
      (Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g (1 - R - ε)) :
        ℝ) < 4 / ε ^ 2 + 1 := by
  intro R
  have hm1 : 1 ≤ m := by omega
  have hR_nonneg : 0 ≤ R := by positivity
  have hR_le_one : R ≤ 1 := by
    have hmN_pos : (0 : ℝ) < (m : ℝ) * N := by positivity
    rw [div_le_one hmN_pos]
    exact_mod_cast (by simpa [mul_comm] using hK : K ≤ m * N)
  have hmk1_pos : (0 : ℝ) < (m : ℝ) - k + 1 := by
    have : (k : ℝ) ≤ m := Nat.cast_le.mpr hkm
    linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h_inv_k : (1 : ℝ) / (k + 1) < ε / 2 := by
    rw [div_lt_div_iff₀ hk1_pos zero_lt_two]
    have h1 : (2 : ℝ) ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_lo
    linarith
  have h_loss1 : (k : ℝ) / (k + 1) * (1 - R) ≥ 1 - R - 1 / (k + 1) := by
    have hid : (k : ℝ) / (k + 1) * (1 - R) = 1 - R - (1 - R) / (k + 1) := by
      field_simp [hk1_pos.ne']
      ring
    have hdiv : (1 - R) / (k + 1) ≤ 1 / (k + 1) :=
      div_le_div_of_nonneg_right (sub_le_self 1 hR_nonneg) hk1_pos.le
    linarith
  have h_loss2 : (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R) ≥
      (k : ℝ) / (k + 1) * (1 - R) - ((k : ℝ) - 1) / (m - k + 1) := by
    have hdiff :
        (k : ℝ) / (k + 1) * (1 - R) -
          (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R) =
        ((k : ℝ) / (k + 1) * R) * (((k : ℝ) - 1) / (m - k + 1)) := by
      field_simp [hk1_pos.ne', hmk1_pos.ne']
      ring
    have hkr_le : (k : ℝ) / (k + 1) * R ≤ 1 := by
      have hk_le1 : (k : ℝ) / (k + 1) ≤ 1 := (div_le_one hk1_pos).mpr (by linarith)
      nlinarith
    have hfrac_nonneg : 0 ≤ ((k : ℝ) - 1) / (m - k + 1) := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
      positivity
    have hprod_le : ((k : ℝ) / (k + 1) * R) * (((k : ℝ) - 1) / (m - k + 1)) ≤
        1 * (((k : ℝ) - 1) / (m - k + 1)) :=
      mul_le_mul_of_nonneg_right hkr_le hfrac_nonneg
    linarith
  have hrad_le : 1 - R - ε ≤ (k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R) := by
    linarith
  obtain ⟨hfin, hcard⟩ :=
    frsCode_listDecodingBall_finite_and_natCard_le γ m N K k hk1 hkm hN hK hinj g
  let L_hi := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g
    ((k : ℝ) / (k + 1) * (1 - (m : ℝ) / (m - k + 1) * R))
  let L_lo := listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → F)) g (1 - R - ε)
  have hsub : L_lo ⊆ L_hi := listDecodingBall_mono (frsCode γ m N K : Set _) g hrad_le
  let _ : Finite ↥L_hi := hfin.to_subtype
  have hinj_inc : Function.Injective (fun x : ↥L_lo ↦ (⟨x.1, hsub x.2⟩ : ↥L_hi)) :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun z : ↥L_hi ↦ (z : Fin N → Fin m → F)) h)
  have hcard_le := (Nat.card_le_card_of_injective _ hinj_inc).trans hcard
  have hkm1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk1
    linarith
  have hkm1_lt : (k : ℝ) - 1 < 2 / ε := by linarith
  have hsq_lt : ((k : ℝ) - 1) ^ 2 < 4 / ε ^ 2 := by
    have h4 : (2 / ε) ^ 2 = 4 / ε ^ 2 := by ring
    rw [← h4]
    exact sq_lt_sq' (by linarith) hkm1_lt
  have hcard_real : (Nat.card ↥L_lo : ℝ) < 4 / ε ^ 2 + 1 := by
    have h1 : (Nat.card ↥L_lo : ℝ) ≤ ((k - 1) ^ 2 + 1 : ℕ) := by exact_mod_cast hcard_le
    have h2 : (((k - 1) ^ 2 + 1 : ℕ) : ℝ) = ((k : ℝ) - 1) ^ 2 + 1 := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub hk1, Nat.cast_one]
    linarith
  exact ⟨hcard_le, hcard_real⟩

private lemma exists_generator_zmod_units (p : ℕ) [Fact (Nat.Prime p)] :
    ∃ u : (ZMod p)ˣ, ∀ y : (ZMod p)ˣ, y ∈ Subgroup.zpowers u :=
  IsCyclic.exists_generator

private lemma orderOf_zmod_unit_coe {p : ℕ} [Fact (Nat.Prime p)] (u : (ZMod p)ˣ) :
    orderOf (u : ZMod p) = orderOf u :=
  orderOf_units

private lemma injective_pow_fin_of_le_orderOf_one {F : Type*} [Field F] {γ : F} (hγ0 : γ ≠ 0)
    {M : ℕ} (hord : M ≤ orderOf γ) :
    Function.Injective (fun t : Fin M ↦ γ ^ (t : ℕ)) := by
  have hord1 : 1 * M ≤ orderOf γ := by simpa using hord
  have hinj := injective_pow_fin_of_le_orderOf hγ0 hord1
  intro t₁ t₂ ht
  exact Fin.ext (Fin.mk.inj (hinj (by simpa using ht :
    γ ^ ((⟨(t₁ : ℕ), by omega⟩ : Fin (1 * M)) : ℕ) =
    γ ^ ((⟨(t₂ : ℕ), by omega⟩ : Fin (1 * M)) : ℕ))))

/-- Existence of a prime field `ZMod p` and generator `γ` whose powers on `Fin M` are pairwise
distinct (`p > M`). -/
private lemma exists_prime_field_injective_pow (M : ℕ) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (γ : ZMod p),
      1 < p ∧ Function.Injective (fun t : Fin M ↦ γ ^ (t : ℕ)) := by
  obtain ⟨p, hpM, hp_prime⟩ := Nat.exists_infinite_primes (M + 1)
  have hp_fact : Fact (Nat.Prime p) := ⟨hp_prime⟩
  obtain ⟨u, hu⟩ := @exists_generator_zmod_units p hp_fact
  have hu_ord : orderOf u = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card, ZMod.card_units]
  have hγ_ord : orderOf (u : ZMod p) = p - 1 := by
    rw [@orderOf_zmod_unit_coe p hp_fact u, hu_ord]
  have hM_ord : M ≤ orderOf (u : ZMod p) := by
    rw [hγ_ord]
    omega
  exact ⟨p, hp_fact, (u : ZMod p), hp_prime.one_lt,
    injective_pow_fin_of_le_orderOf_one u.ne_zero hM_ord⟩

private lemma exists_explicit_frsCode_fixed_k_aux
    (k a b : ℕ) (hk : 1 ≤ k) (ε : ℝ)
    (p : ℕ) [Fact (Nat.Prime p)] (γ : ZMod p)
    (m N K : ℕ) (hm1 : 1 ≤ m) (hkm : k ≤ m) (hN1 : 1 ≤ N) (hK1 : 1 ≤ K) (hKmN : K ≤ m * N)
    (hp1 : 1 < p) (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (hrate_eq : (K : ℝ) / ((m : ℝ) * N) = (a : ℝ) / b)
    (hε_cond : ((k : ℝ) - 1) * ((K : ℝ) / ((m : ℝ) * N)) ≤ ε * ((m : ℝ) - k + 1)) :
    codeRate (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) = (a : ℝ) / b ∧
      1 - (a : ℝ) / b <
        codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) ∧
      ∀ g : Fin N → Fin m → ZMod p,
        Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) g
          ((k : ℝ) / (k + 1) * (1 - (a : ℝ) / b - ε))) ≤ (k - 1) ^ 2 + 1 := by
  have hp_card : 1 < Fintype.card (ZMod p) := by simpa [ZMod.card] using hp1
  have hrate : codeRate (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) = (a : ℝ) / b := by
    rw [codeRate_frsCode hp_card hm1 hN1 hKmN hinj, hrate_eq]
  have hdist : 1 - (a : ℝ) / b <
      codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) := by
    rw [← hrate_eq]
    exact one_sub_rate_lt_codeFractionalDist_frsCode hinj hK1 hKmN
  refine ⟨hrate, hdist, fun g ↦ ?_⟩
  have hres := frsCode_listDecodingBall_sub_eps_card_le
    γ m N K k hk hkm hN1 hKmN hinj ε hε_cond g
  dsimp at hres
  rwa [hrate_eq] at hres

/-- **Explicit finite-field construction for fixed `k`** (`main.tex` lines 36–37, `overview.tex`
line 71): for any `k ≥ 1`, rational design rate `R = a / b` (`0 < a < b`), `ε > 0`, and
blocklength lower bound `N₀`, there explicitly exist a prime `p`, a primitive root
`γ : ZMod p`, and `m, N, K` with `N₀ ≤ N` such that `frsCode γ m N K` has exact rate `a / b`,
fractional minimum distance `> 1 - a / b`, and list size at most `(k - 1) ^ 2 + 1` at open
radius `(k / (k + 1)) * (1 - a / b - ε)`. -/
theorem exists_explicit_frsCode_fixed_k_list_size
    (k a b N₀ : ℕ) (hk : 1 ≤ k) (ha : 0 < a) (hab : a < b) (ε : ℝ) (hε : 0 < ε) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (γ : ZMod p) (m N K : ℕ),
      N₀ ≤ N ∧
      codeRate (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) = (a : ℝ) / b ∧
      1 - (a : ℝ) / b <
        codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) ∧
      ∀ g : Fin N → Fin m → ZMod p,
        Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) g
          ((k : ℝ) / (k + 1) * (1 - (a : ℝ) / b - ε))) ≤ (k - 1) ^ 2 + 1 := by
  let s : ℕ := Nat.ceil ((k : ℝ) / ε)
  let m : ℕ := k + s
  let t : ℕ := max N₀ 1
  let N : ℕ := b * t
  let K : ℕ := m * a * t
  have hkm : k ≤ m := Nat.le_add_right k s
  have hm1 : 1 ≤ m := by omega
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  have hN₀ : N₀ ≤ N := by
    calc N₀ ≤ t := le_max_left N₀ 1
      _ = 1 * t := (one_mul t).symm
      _ ≤ b * t := Nat.mul_le_mul_right t (by omega)
  have hK1 : 1 ≤ K :=
    Nat.mul_pos (Nat.mul_pos hm1 ha) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  have hKmN : K ≤ m * N := by
    calc K = m * a * t := rfl
      _ ≤ m * b * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left m hab.le)
      _ = m * (b * t) := by ring
  obtain ⟨p, hp_fact, γ, hp1, hinj⟩ := exists_prime_field_injective_pow (m * N)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : (t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)))
  have hrate_eq : (K : ℝ) / ((m : ℝ) * N) = (a : ℝ) / b := by
    dsimp [K, N]
    push_cast
    field_simp [hm_ne, hb_ne, ht_ne]
  have hε_cond : ((k : ℝ) - 1) * ((K : ℝ) / ((m : ℝ) * N)) ≤ ε * ((m : ℝ) - k + 1) := by
    rw [hrate_eq]
    have hs_ge : (k : ℝ) / ε ≤ s := Nat.le_ceil _
    have hk_le_εs : (k : ℝ) ≤ (s : ℝ) * ε := (div_le_iff₀ hε).mp hs_ge
    have hmk1 : (m : ℝ) - k + 1 = (s : ℝ) + 1 := by
      dsimp [m]
      push_cast
      ring
    have hab_le1 : (a : ℝ) / b ≤ 1 := by
      rw [div_le_one (Nat.cast_pos.mpr (by omega))]
      exact_mod_cast hab.le
    have hkm1_nonneg : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      linarith
    rw [hmk1]
    nlinarith
  have hres := @exists_explicit_frsCode_fixed_k_aux k a b hk ε p hp_fact γ m N K
    hm1 hkm hN1 hK1 hKmN hp1 hinj hrate_eq hε_cond
  exact ⟨p, hp_fact, γ, m, N, K, hN₀, hres⟩

private lemma exists_explicit_frsCode_capacity_aux
    (a b : ℕ) {ε : ℝ} (hε : 0 < ε)
    (p : ℕ) [Fact (Nat.Prime p)] (γ : ZMod p)
    (m N K k : ℕ) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hkm : k ≤ m) (hN1 : 1 ≤ N) (hK1 : 1 ≤ K)
    (hKmN : K ≤ m * N) (hp1 : 1 < p)
    (hinj : Function.Injective fun t : Fin (m * N) ↦ γ ^ (t : ℕ))
    (hrate_eq : (K : ℝ) / ((m : ℝ) * N) = (a : ℝ) / b)
    (hk_lo : 2 / ε ≤ k) (hk_hi : (k : ℝ) < 2 / ε + 1)
    (hm_cond : ((k : ℝ) - 1) / (m - k + 1) ≤ ε / 2) :
    codeRate (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) = (a : ℝ) / b ∧
      1 - (a : ℝ) / b <
        codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) ∧
      ∀ g : Fin N → Fin m → ZMod p,
        (Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) g
          (1 - (a : ℝ) / b - ε)) : ℝ) < 4 / ε ^ 2 + 1 := by
  have hp_card : 1 < Fintype.card (ZMod p) := by simpa [ZMod.card] using hp1
  have hrate : codeRate (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) = (a : ℝ) / b := by
    rw [codeRate_frsCode hp_card hm1 hN1 hKmN hinj, hrate_eq]
  have hdist : 1 - (a : ℝ) / b <
      codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) := by
    rw [← hrate_eq]
    exact one_sub_rate_lt_codeFractionalDist_frsCode hinj hK1 hKmN
  refine ⟨hrate, hdist, fun g ↦ ?_⟩
  have hres := (frsCode_listDecodingBall_capacity_card_lt
    γ m N K k hk1 hkm hN1 hKmN hinj hε hk_lo hk_hi hm_cond g).2
  dsimp at hres
  rwa [hrate_eq] at hres

/-- **Explicit finite-field capacity-achieving construction** (`main.tex` line 33, `overview.tex`
line 46): for any rational design rate `R = a / b` (`0 < a < b`), `0 < ε`, and blocklength
lower bound `N₀`, there explicitly exist a prime `p`, a primitive root `γ : ZMod p`, and
`m, N, K` with `N₀ ≤ N` such that `frsCode γ m N K` has exact rate `a / b`, fractional minimum
distance `> 1 - a / b`, and list size strictly less than `4 / ε ^ 2 + 1` at open radius
`1 - a / b - ε`. -/
theorem exists_explicit_frsCode_capacity_list_size
    (a b N₀ : ℕ) (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (γ : ZMod p) (m N K : ℕ),
      N₀ ≤ N ∧
      codeRate (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) = (a : ℝ) / b ∧
      1 - (a : ℝ) / b <
        codeFractionalDist (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) ∧
      ∀ g : Fin N → Fin m → ZMod p,
        (Nat.card ↥(listDecodingBall (frsCode γ m N K : Set (Fin N → Fin m → ZMod p)) g
          (1 - (a : ℝ) / b - ε)) : ℝ) < 4 / ε ^ 2 + 1 := by
  let k : ℕ := Nat.ceil ((2 : ℝ) / ε)
  have hk_pos : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have hk1 : 1 ≤ k := hk_pos
  have hk_lo : (2 : ℝ) / ε ≤ k := Nat.le_ceil ((2 : ℝ) / ε)
  have hk_hi : (k : ℝ) < (2 : ℝ) / ε + 1 := by
    exact Nat.ceil_lt_add_one (by positivity)
  let s : ℕ := Nat.ceil (2 * ((k : ℝ) - 1) / ε)
  let m : ℕ := k + s
  let t : ℕ := max N₀ 1
  let N : ℕ := b * t
  let K : ℕ := m * a * t
  have hkm : k ≤ m := Nat.le_add_right k s
  have hm1 : 1 ≤ m := by omega
  have hN1 : 1 ≤ N := Nat.mul_pos (by omega) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  have hN₀ : N₀ ≤ N := by
    calc N₀ ≤ t := le_max_left N₀ 1
      _ = 1 * t := (one_mul t).symm
      _ ≤ b * t := Nat.mul_le_mul_right t (by omega)
  have hK1 : 1 ≤ K :=
    Nat.mul_pos (Nat.mul_pos hm1 ha) (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1))
  have hKmN : K ≤ m * N := by
    calc K = m * a * t := rfl
      _ ≤ m * b * t := Nat.mul_le_mul_right t (Nat.mul_le_mul_left m hab.le)
      _ = m * (b * t) := by ring
  obtain ⟨p, hp_fact, γ, hp1, hinj⟩ := exists_prime_field_injective_pow (m * N)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ht_ne : (t : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)))
  have hrate_eq : (K : ℝ) / ((m : ℝ) * N) = (a : ℝ) / b := by
    dsimp [K, N]
    push_cast
    field_simp [hm_ne, hb_ne, ht_ne]
  have hm_cond : ((k : ℝ) - 1) / (m - k + 1) ≤ ε / 2 := by
    have hs_ge : 2 * ((k : ℝ) - 1) / ε ≤ s := Nat.le_ceil _
    have h2k : 2 * ((k : ℝ) - 1) ≤ (s : ℝ) * ε := (div_le_iff₀ hε).mp hs_ge
    have hmk1_eq : (m : ℝ) - k + 1 = (s : ℝ) + 1 := by
      dsimp [m]
      push_cast
      ring
    have hmk1_pos : (0 : ℝ) < (m : ℝ) - k + 1 := by linarith
    rw [hmk1_eq, div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hres := @exists_explicit_frsCode_capacity_aux a b ε hε p hp_fact γ m N K k
    hk1 hm1 hkm hN1 hK1 hKmN hp1 hinj hrate_eq hk_lo hk_hi hm_cond
  exact ⟨p, hp_fact, γ, m, N, K, hN₀, hres⟩

end CapacityAndExplicit

/-! ### 6. Concrete non-vacuity witnesses over `ZMod 37` -/

section ConcreteWitness

local instance instFactPrimeThirtySevenPaper : Fact (Nat.Prime 37) := ⟨by decide⟩

private theorem injective_pow_fin_zmod_thirtyseven_paper :
    Function.Injective (fun t : Fin (5 * 7) ↦ (2 : ZMod 37) ^ (t : ℕ)) := by
  decide

/-- Non-vacuity witness for `\label{thm:folded_main}` over `ZMod 37` (`γ = 2`, `m = 5`, `N = 7`,
`K = 7`, `R = 1 / 5`, `k = 3`, `d = 2`): on the `2`-dimensional affine subspace
`H = (frsCode (2 : ZMod 37) 5 7 2).toAffineSubspace` inside `frsCode (2 : ZMod 37) 5 7 7`
(minimum block distance `6`), the intersection with the open ball of radius `1 / 2` around `g = 0`
is nonempty and has cardinality at most `(3 - 1) * 2 + 1 = 5`. -/
theorem frsCode_zmod_thirtyseven_dimTwo_inter_witness :
    let C := frsCode (2 : ZMod 37) 5 7 7
    let H : AffineSubspace (ZMod 37) (Fin 7 → Fin 5 → ZMod 37) :=
      (frsCode (2 : ZMod 37) 5 7 2).toAffineSubspace
    let L := (H : Set (Fin 7 → Fin 5 → ZMod 37)) ∩
      listDecodingBall (C : Set (Fin 7 → Fin 5 → ZMod 37)) 0 (1 / 2)
    Module.finrank (ZMod 37) H.direction = 2 ∧
    (C : Set (Fin 7 → Fin 5 → ZMod 37)).hammingMinDist = 6 ∧
    1 ≤ Nat.card ↥L ∧ Nat.card ↥L ≤ 5 := by
  intro C H L
  have hHdim : Module.finrank (ZMod 37) H.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]
    exact finrank_frsCode injective_pow_fin_zmod_thirtyseven_paper (by omega)
  have hdmin : (C : Set (Fin 7 → Fin 5 → ZMod 37)).hammingMinDist = 6 := by
    simpa [C] using hammingMinDist_frsCode injective_pow_fin_zmod_thirtyseven_paper
      (by omega) (by omega)
  have hHC : (H : Set (Fin 7 → Fin 5 → ZMod 37)) ⊆ C :=
    frsCode_mono (2 : ZMod 37) 5 7 (by omega)
  have hub : Nat.card ↥L ≤ 5 := by
    have hmain := affine_inter_listDecodingBall_frsCode_le
      (2 : ZMod 37) 5 7 7 2 3 (by omega) (by omega) (by omega) (by omega)
      injective_pow_fin_zmod_thirtyseven_paper 0 H hHC hHdim
    dsimp only at hmain
    have hrad : ((3 : ℕ) : ℝ) / ((3 : ℕ) + 1) *
        (1 - ((5 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) + 1) *
          (((7 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) * ((7 : ℕ) : ℝ)))) = (1 / 2 : ℝ) := by
      norm_num
    rw [hrad] at hmain
    simpa [L, C] using hmain
  have hlb : 1 ≤ Nat.card ↥L := by
    have h0L : (0 : Fin 7 → Fin 5 → ZMod 37) ∈ L := by
      rw [Set.mem_inter_iff, mem_listDecodingBall]
      refine ⟨Submodule.zero_mem _, Submodule.zero_mem _, ?_⟩
      rw [fractionalHammingDist_frs_eq, hammingDist_self]
      norm_num
    have hne : Nonempty ↥L := ⟨⟨0, h0L⟩⟩
    exact Nat.card_pos
  exact ⟨hHdim, hdmin, hlb, hub⟩

/-- Non-vacuity witness for `\label{thm:folded_rs}` over `ZMod 37` (`γ = 2`, `m = 5`, `N = 7`,
`K = 7`, `R = 1 / 5`, `k = 3`): for every `g : Fin 7 → Fin 5 → ZMod 37`, the open list-decoding
ball of radius `1 / 2` in `frsCode (2 : ZMod 37) 5 7 7` (beyond unique decoding radius `3 / 7`)
has cardinality at most `(3 - 1) ^ 2 + 1 = 5`, and is nonempty at `g = 0`. -/
theorem frsCode_zmod_thirtyseven_list_witness :
    let C := frsCode (2 : ZMod 37) 5 7 7
    (∀ g : Fin 7 → Fin 5 → ZMod 37,
      Nat.card ↥(listDecodingBall (C : Set (Fin 7 → Fin 5 → ZMod 37)) g (1 / 2)) ≤ 5) ∧
    1 ≤ Nat.card ↥(listDecodingBall (C : Set (Fin 7 → Fin 5 → ZMod 37)) 0 (1 / 2)) := by
  intro C
  refine ⟨fun g ↦ ?_, ?_⟩
  · have hmain := frsCode_listDecodingBall_card_le
      (2 : ZMod 37) 5 7 7 3 (by omega) (by omega) (by omega) (by omega)
      injective_pow_fin_zmod_thirtyseven_paper g
    dsimp only at hmain
    have hrad : ((3 : ℕ) : ℝ) / ((3 : ℕ) + 1) *
        (1 - ((5 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) - ((3 : ℕ) : ℝ) + 1) *
          (((7 : ℕ) : ℝ) / (((5 : ℕ) : ℝ) * ((7 : ℕ) : ℝ)))) = (1 / 2 : ℝ) := by
      norm_num
    rw [hrad] at hmain
    simpa [C] using hmain
  · have h0L : (0 : Fin 7 → Fin 5 → ZMod 37) ∈
        listDecodingBall (C : Set (Fin 7 → Fin 5 → ZMod 37)) 0 (1 / 2) := by
      rw [mem_listDecodingBall]
      refine ⟨Submodule.zero_mem _, ?_⟩
      rw [fractionalHammingDist_frs_eq, hammingDist_self]
      norm_num
    have hne : Nonempty ↥(listDecodingBall (C : Set (Fin 7 → Fin 5 → ZMod 37)) 0 (1 / 2)) :=
      ⟨⟨0, h0L⟩⟩
    exact Nat.card_pos

end ConcreteWitness

end Papers.arxiv_2410_09031
