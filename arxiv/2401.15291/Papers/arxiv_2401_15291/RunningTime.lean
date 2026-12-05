module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dorsa Fathollahi, Mary Wootters, "Improved
   Construction of Robust Gray Code", arXiv:2401.15291 (v1), https://arxiv.org/abs/2401.15291v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finite
public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
public import Papers.arxiv_2401_15291.Decoder

/-!
# Running-Time Complexity and Reed–Muller Row-Weight Remark (`lem:running time`)

Formalizes the asymptotic length relationships `d = Θ(n)` and `d = O(log N)`, operation-count
models mirroring `computeR` (`alg:compr`), `brc`, `encG`, and `decG` (`alg:Dec`), the asymptotic
bounds `O(T_{dec_C} + T_{enc_C} + d)` (`decG`), `O(T_{enc_C})` (`encG`), and `O(d^2)` without
row-weight precomputation (`L484–L504`), together with the binary Reed–Muller `RM(r, m)` generator
row-weight identity `‖a_z‖ = 2^(m - t)` (`L494`).

## Main declarations

- `Papers.arxiv_2401_15291.dim_le_length_of_linearIndependent`: `k ≤ n` for full-rank generator
  matrices `A : Matrix (Fin k) (Fin n) (ZMod 2)`.
- `Papers.arxiv_2401_15291.blockLen_isTheta_length`: `d_m = Θ(n_m)` (`2n_m ≤ d_m ≤ 5n_m`).
- `Papers.arxiv_2401_15291.blockLen_isBigO_logN`: `d_m = O(log_2 N_m)` for constant-rate base
  code families.
- `Papers.arxiv_2401_15291.computeRStepCount`, `brcStepCount`, `encGStepCount`, `decGStepCount`:
  structural operation counts for `alg:compr`, BRC conversion, `encG`, and `decG`.
- `Papers.arxiv_2401_15291.decGStepCount_isBigO`, `encGStepCount_isBigO`,
  `decGStepCount_unprecomputed_isBigO`, `precomputeRowWeights_le_sq`: `lem:running time` and its
  table-precomputation / on-the-fly remark (`L484–L504`).
- `Papers.arxiv_2401_15291.hammingNorm_reedMullerCodeBasis`,
  `Papers.arxiv_2401_15291.hammingNorm_reedMullerGenMatrix_row`: exact `2 ^ (m - t)` row
  weights on `TauCeti.reedMullerCode (ZMod 2) r m` (`L494`).

## Source correspondence

Corresponds to `arxiv_version.tex` (`arXiv:2401.15291v1`,
lines `484–504`).

## Formalization Notes

- In `lem:running time` (`L487`), the generator matrix `A_C` is described as having rows `a_z` for
  `z ∈ {0, ..., 2^k - 1}` rather than `z ∈ {0, ..., k - 1}` (as in `def:order-c` `L160` and
  `alg:compr` `L364`).
-/

public section

namespace Papers.arxiv_2401_15291

/-! ### Dimension and Length Asymptotics (`d = Θ(n)`, `d = O(log N)`, Majority `o(n)`) -/

/-- Any `k × n` binary matrix with linearly independent rows satisfies `k ≤ n`. -/
lemma dim_le_length_of_linearIndependent {k n : ℕ} (A : Matrix (Fin k) (Fin n) (ZMod 2))
    (hli : LinearIndependent (ZMod 2) A.row) : k ≤ n := by
  have hle := hli.fintype_card_le_finrank
  simpa [Module.finrank_pi_fintype, Module.finrank_self] using hle

/-- Elementary non-asymptotic bounds `2 * n ≤ blockLen n (codeMinDist C) ≤ 5 * n` when `k ≥ 1`.
-/
lemma blockLen_bounds {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) :
    2 * n ≤ blockLen n (codeMinDist C) ∧ blockLen n (codeMinDist C) ≤ 5 * n := by
  have hmem : A.row ⟨0, hk⟩ ∈ C := by
    rw [← (TauCeti.LinearCode.isGeneratorMatrix_def C A).mp hG]
    exact Matrix.row_mem_generatedBy A ⟨0, hk⟩
  have hD_le : codeMinDist C ≤ hammingNorm (A.row ⟨0, hk⟩) := by
    rw [codeMinDist_def]
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hmem (hli.ne_zero ⟨0, hk⟩)
  have hnorm_le : hammingNorm (A.row ⟨0, hk⟩) ≤ n := by
    simpa [Fintype.card_fin] using (hammingNorm_le_card_fintype (x := A.row ⟨0, hk⟩))
  rw [blockLen_def]
  omega

/-- `L498`: the block length `d_m = blockLen (n m) (codeMinDist (C m))` satisfies `d_m = Θ(n_m)`
(both `d_m = O(n_m)` and `n_m = O(d_m)`). -/
theorem blockLen_isTheta_length {n k : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row) :
    (fun m ↦ (blockLen (n m) (codeMinDist (C m)) : ℝ)) =Θ[Filter.atTop]
      (fun m ↦ (n m : ℝ)) := by
  refine ⟨?_, ?_⟩
  · refine Asymptotics.isBigO_of_le' (c := (5 : ℝ)) Filter.atTop fun m ↦ ?_
    have hb := (blockLen_bounds (hk m) (hG m) (hli m)).2
    have hle : (blockLen (n m) (codeMinDist (C m)) : ℝ) ≤ 5 * (n m : ℝ) := by exact_mod_cast hb
    rw [Real.norm_natCast, Real.norm_natCast]
    exact hle
  · refine Asymptotics.isBigO_of_le' (c := (1 : ℝ)) Filter.atTop fun m ↦ ?_
    have hb := (blockLen_bounds (hk m) (hG m) (hli m)).1
    have hle : (n m : ℝ) ≤ 1 * (blockLen (n m) (codeMinDist (C m)) : ℝ) := by
      rw [one_mul]
      exact_mod_cast (show n m ≤ blockLen (n m) (codeMinDist (C m)) by omega)
    rw [Real.norm_natCast, Real.norm_natCast]
    exact hle

/-- `L498`: for any constant-rate family of linear codes with `k_m / n_m → R > 0` and
`n_m → ∞`, the block length satisfies `d_m = O(log_2 N_m)`. -/
theorem blockLen_isBigO_logN {n k : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    {R : ℝ} (hR : 0 < R)
    (hn : Filter.Tendsto (fun m ↦ (n m : ℝ)) Filter.atTop Filter.atTop)
    (hrate : Filter.Tendsto (fun m ↦ (k m : ℝ) / (n m : ℝ)) Filter.atTop (nhds R)) :
    (fun m ↦ (blockLen (n m) (codeMinDist (C m)) : ℝ)) =O[Filter.atTop]
      (fun m ↦ Real.logb 2 (blockLengthN (codeMinDist (C m)) (A m) : ℝ)) := by
  have hk_atTop : Filter.Tendsto (fun m ↦ (k m : ℝ)) Filter.atTop Filter.atTop := by
    have hmul : Filter.Tendsto (fun m ↦ ((k m : ℝ) / (n m : ℝ)) * (n m : ℝ))
        Filter.atTop Filter.atTop := Filter.Tendsto.pos_mul_atTop hR hrate hn
    refine hmul.congr' ?_
    filter_upwards [hn.eventually_gt_atTop 0] with m hnm
    have hne : (n m : ℝ) ≠ 0 := hnm.ne'
    field_simp
  have hk_ev : ∀ᶠ m in Filter.atTop, (2 : ℝ) ≤ (k m : ℝ) := hk_atTop.eventually_ge_atTop 2
  have hr_ev : ∀ᶠ m in Filter.atTop, R / 2 ≤ (k m : ℝ) / (n m : ℝ) :=
    hrate (Ici_mem_nhds (by linarith))
  have hn_pos : ∀ᶠ m in Filter.atTop, (0 : ℝ) < (n m : ℝ) := hn.eventually_gt_atTop 0
  rw [Asymptotics.isBigO_iff]
  refine ⟨20 / R, ?_⟩
  filter_upwards [hk_ev, hr_ev, hn_pos] with m hkm hrm hnm
  have hd_pos : (0 : ℝ) < (blockLen (n m) (codeMinDist (C m)) : ℝ) := by
    have hb := (blockLen_bounds (hk m) (hG m) (hli m)).1
    have h0 : 0 < n m := by exact_mod_cast hnm
    exact_mod_cast (by omega : 0 < blockLen (n m) (codeMinDist (C m)))
  have hlog := (encG_rate_bounds (hk m) (hG m) (hli m)).1
  have hlog_ge : (k m : ℝ) - 1 ≤ Real.logb 2 (blockLengthN (codeMinDist (C m)) (A m) : ℝ) :=
    (div_le_div_iff_of_pos_right hd_pos).mp hlog
  have hkm_half : (k m : ℝ) / 2 ≤ (k m : ℝ) - 1 := by linarith
  have hlog_pos : (k m : ℝ) / 2 ≤ Real.logb 2 (blockLengthN (codeMinDist (C m)) (A m) : ℝ) :=
    hkm_half.trans hlog_ge
  have hkn : (R / 2) * (n m : ℝ) ≤ (k m : ℝ) := (le_div_iff₀ hnm).mp hrm
  have hd_le : (blockLen (n m) (codeMinDist (C m)) : ℝ) ≤ 5 * (n m : ℝ) := by
    exact_mod_cast (blockLen_bounds (hk m) (hG m) (hli m)).2
  have hnonneg_log : 0 ≤ Real.logb 2 (blockLengthN (codeMinDist (C m)) (A m) : ℝ) := by
    linarith
  rw [Real.norm_natCast, Real.norm_of_nonneg hnonneg_log]
  calc (blockLen (n m) (codeMinDist (C m)) : ℝ)
      ≤ 5 * (n m : ℝ) := hd_le
    _ = (20 / R) * ((R / 2) * (n m : ℝ) / 2) := by have hR0 := hR.ne'; field_simp; ring
    _ ≤ (20 / R) * ((k m : ℝ) / 2) := by
        refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hkn (by norm_num)) ?_
        positivity
    _ ≤ (20 / R) * Real.logb 2 (blockLengthN (codeMinDist (C m)) (A m) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_pos (by positivity)

/-- `L503`: under `D(C_m) = o(n_m)`, the majority-vote cost on the three `D(C_m)`-bit
repetition chunks is `o(n_m)`. -/
theorem majSteps_isLittleO {n : ℕ → ℕ} {D : ℕ → ℕ}
    (hD : (fun m ↦ (D m : ℝ)) =o[Filter.atTop] (fun m ↦ (n m : ℝ))) :
    (fun m ↦ (3 * D m : ℝ)) =o[Filter.atTop] (fun m ↦ (n m : ℝ)) := by
  have hc := hD.const_mul_left 3
  simpa [Nat.cast_mul, Nat.cast_ofNat] using hc

/-! ### Algorithm Operation-Count Model and `lem:running time` (`L484–L504`) -/

/-- Operation count of `computeR` (`alg:compr`, `L362–L369`): `k` loop iterations (`z ∈ Fin k`),
each computing `‖a_z‖` (cost `rowWeightCost`) and updating the accumulator in `O(1)` time. -/
def computeRStepCount (k rowWeightCost : ℕ) : ℕ :=
  k * (rowWeightCost + 1) + 1

@[simp]
lemma computeRStepCount_def (k rowWeightCost : ℕ) :
    computeRStepCount k rowWeightCost = k * (rowWeightCost + 1) + 1 := (rfl)

/-- Operation count of Binary Reflected Code evaluation and inversion (`R_k` and `R_k⁻¹`). -/
def brcStepCount (k : ℕ) : ℕ := k

@[simp]
lemma brcStepCount_def (k : ℕ) : brcStepCount k = k := (rfl)

/-- Operation count of `encG`: at most two `encC` calls, `brc` and `computeR` index lookups,
and `blockLen n D`-coordinate interpolation. -/
def encGStepCount (n D k tEncC rowWeightCost : ℕ) : ℕ :=
  2 * tEncC + brcStepCount k + computeRStepCount k rowWeightCost + blockLen n D

@[simp]
lemma encGStepCount_def (n D k tEncC rowWeightCost : ℕ) :
    encGStepCount n D k tEncC rowWeightCost =
      2 * tEncC + brcStepCount k + computeRStepCount k rowWeightCost + blockLen n D := (rfl)

/-- Operation count of `decG` (`alg:Dec`, `L391–L474`): two `decC` calls, three `D`-bit
majority votes, two `brc`/`brc⁻¹` calls, two `encC` calls, two `computeR` calls, `O(d)` unary
decoding (`≤ d` incremental distance updates) and slice operations, plus at most two `encG`
evaluations (`encC` reused from above plus `O(d)` coordinate work). -/
def decGStepCount (n D k tDecC tEncC rowWeightCost : ℕ) : ℕ :=
  2 * tDecC + 3 * D + 2 * brcStepCount k + 2 * tEncC + 2 * computeRStepCount k rowWeightCost +
    6 * blockLen n D

@[simp]
lemma decGStepCount_def (n D k tDecC tEncC rowWeightCost : ℕ) :
    decGStepCount n D k tDecC tEncC rowWeightCost =
      2 * tDecC + 3 * D + 2 * brcStepCount k + 2 * tEncC +
        2 * computeRStepCount k rowWeightCost + 6 * blockLen n D := (rfl)

/-- Cost of precomputing all `k` row weights `‖a_z‖` of an `k × n` generator matrix (`L495`). -/
def precomputeRowWeightsStepCount (k n : ℕ) : ℕ := k * n

@[simp]
lemma precomputeRowWeightsStepCount_def (k n : ℕ) :
    precomputeRowWeightsStepCount k n = k * n := (rfl)

lemma precomputeRowWeights_le_sq {k n : ℕ} {C : TauCeti.LinearCode (ZMod 2) (Fin n)}
    {A : Matrix (Fin k) (Fin n) (ZMod 2)} (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A)
    (hli : LinearIndependent (ZMod 2) A.row) :
    precomputeRowWeightsStepCount k n ≤ (blockLen n (codeMinDist C)) ^ 2 := by
  have hk_le := dim_le_length_of_linearIndependent A hli
  have hn_le : n ≤ blockLen n (codeMinDist C) := by
    have := (blockLen_bounds hk hG hli).1; omega
  rw [precomputeRowWeightsStepCount_def, sq]
  exact Nat.mul_le_mul (hk_le.trans hn_le) hn_le

private lemma computeRStepCount_le_mul_blockLen {k n rowCost M : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin n)} {A : Matrix (Fin k) (Fin n) (ZMod 2)}
    (hk : 1 ≤ k) (hG : C.IsGeneratorMatrix A) (hli : LinearIndependent (ZMod 2) A.row)
    (hm : rowCost ≤ M) :
    k ≤ blockLen n (codeMinDist C) ∧ 1 ≤ blockLen n (codeMinDist C) ∧
      computeRStepCount k rowCost ≤ (M + 2) * blockLen n (codeMinDist C) := by
  have hk_le := dim_le_length_of_linearIndependent A hli
  have hd_lo := (blockLen_bounds hk hG hli).1
  have hk_hd : k ≤ blockLen n (codeMinDist C) := by omega
  have h1_hd : 1 ≤ blockLen n (codeMinDist C) := hk.trans hk_hd
  refine ⟨hk_hd, h1_hd, ?_⟩
  rw [computeRStepCount_def]
  calc k * (rowCost + 1) + 1
      ≤ blockLen n (codeMinDist C) * (M + 1) + blockLen n (codeMinDist C) :=
        Nat.add_le_add (Nat.mul_le_mul hk_hd (Nat.add_le_add_right hm 1)) h1_hd
    _ = (M + 2) * blockLen n (codeMinDist C) := by ring

/-- `L503`: when `‖a_z‖` can be computed in `O(1)` time (`rowWeightCost = O(1)`), `computeR` runs
in `O(k) = O(d)` time. -/
theorem computeRStepCount_isBigO {n k rowCost : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    (M : ℕ) (hM : ∀ᶠ m in Filter.atTop, rowCost m ≤ M) :
    (fun m ↦ (computeRStepCount (k m) (rowCost m) : ℝ)) =O[Filter.atTop]
      (fun m ↦ (blockLen (n m) (codeMinDist (C m)) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(M + 2 : ℝ), ?_⟩
  filter_upwards [hM] with m hm
  have hstep := (computeRStepCount_le_mul_blockLen (hk m) (hG m) (hli m) hm).2.2
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hstep

/-- `lem:running time` (`L488`): when `‖a_z‖` can be computed in `O(1)` time, `decG` runs in time
`O(T_{dec_C} + T_{enc_C} + d)`. -/
theorem decGStepCount_isBigO {n k tDecC tEncC rowCost : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    (M : ℕ) (hM : ∀ᶠ m in Filter.atTop, rowCost m ≤ M) :
    (fun m ↦ (decGStepCount (n m) (codeMinDist (C m)) (k m) (tDecC m) (tEncC m)
      (rowCost m) : ℝ)) =O[Filter.atTop]
      (fun m ↦ (tDecC m + tEncC m + blockLen (n m) (codeMinDist (C m)) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(2 * M + 13 : ℝ), ?_⟩
  filter_upwards [hM] with m hm
  obtain ⟨hk_hd, _, hcr⟩ := computeRStepCount_le_mul_blockLen (hk m) (hG m) (hli m) hm
  set D := codeMinDist (C m)
  set d := blockLen (n m) D
  have h3D_le : 3 * D ≤ d := by dsimp only [d]; rw [blockLen_def]; omega
  have hstep : decGStepCount (n m) D (k m) (tDecC m) (tEncC m) (rowCost m) ≤
      (2 * M + 13) * (tDecC m + tEncC m + d) := by
    rw [decGStepCount_def, brcStepCount_def]
    nlinarith
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hstep

/-- `lem:running time` (`L490`): `encG` runs in time `O(T_{enc_C} + d)` whenever `rowCost = O(1)`,
and in time `O(T_{enc_C})` whenever `n ≤ T_{enc_C}` (as output length is `n = Θ(d)`). -/
theorem encGStepCount_isBigO_add {n k tEncC rowCost : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    (M : ℕ) (hM : ∀ᶠ m in Filter.atTop, rowCost m ≤ M) :
    (fun m ↦ (encGStepCount (n m) (codeMinDist (C m)) (k m) (tEncC m) (rowCost m) : ℝ))
      =O[Filter.atTop]
      (fun m ↦ (tEncC m + blockLen (n m) (codeMinDist (C m)) : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨(M + 4 : ℝ), ?_⟩
  filter_upwards [hM] with m hm
  obtain ⟨hk_hd, _, hcr⟩ := computeRStepCount_le_mul_blockLen (hk m) (hG m) (hli m) hm
  set D := codeMinDist (C m)
  set d := blockLen (n m) D
  have hstep : encGStepCount (n m) D (k m) (tEncC m) (rowCost m) ≤
      (M + 4) * (tEncC m + d) := by
    rw [encGStepCount_def, brcStepCount_def]
    nlinarith
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hstep

/-- `lem:running time` (`L490`): when base encoding writes at least `Ω(n)` output bits
(`n m ≤ T_{enc_C}(m)`) and `‖a_z‖` takes `O(1)` time, `encG` runs in `O(T_{enc_C})`. -/
theorem encGStepCount_isBigO {n k tEncC rowCost : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    (M : ℕ) (hM : ∀ᶠ m in Filter.atTop, rowCost m ≤ M)
    (htEnc : ∀ᶠ m in Filter.atTop, n m ≤ tEncC m) :
    (fun m ↦ (encGStepCount (n m) (codeMinDist (C m)) (k m) (tEncC m) (rowCost m) : ℝ))
      =O[Filter.atTop] (fun m ↦ (tEncC m : ℝ)) := by
  have h1 := encGStepCount_isBigO_add (tEncC := tEncC) C A hk hG hli M hM
  have h2 : (fun m ↦ (tEncC m + blockLen (n m) (codeMinDist (C m)) : ℝ)) =O[Filter.atTop]
      (fun m ↦ (tEncC m : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨6, ?_⟩
    filter_upwards [htEnc] with m htm
    have hd_le := (blockLen_bounds (hk m) (hG m) (hli m)).2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_natCast]
    have hle : tEncC m + blockLen (n m) (codeMinDist (C m)) ≤ 6 * tEncC m := by omega
    exact_mod_cast hle
  exact h1.trans h2

/-- Footnote (`L497`): if row weights `‖a_z‖` are computed on the fly in time `O(n)` (`rowCost ≤ n`)
without precomputation, `decG` runs in time `O(T_{dec_C} + T_{enc_C} + d^2)`. -/
theorem decGStepCount_unprecomputed_isBigO {n k tDecC tEncC rowCost : ℕ → ℕ}
    (C : ∀ m, TauCeti.LinearCode (ZMod 2) (Fin (n m)))
    (A : ∀ m, Matrix (Fin (k m)) (Fin (n m)) (ZMod 2))
    (hk : ∀ m, 1 ≤ k m) (hG : ∀ m, (C m).IsGeneratorMatrix (A m))
    (hli : ∀ m, LinearIndependent (ZMod 2) (A m).row)
    (hrow : ∀ᶠ m in Filter.atTop, rowCost m ≤ n m) :
    (fun m ↦ (decGStepCount (n m) (codeMinDist (C m)) (k m) (tDecC m) (tEncC m)
      (rowCost m) : ℝ)) =O[Filter.atTop]
      (fun m ↦ (tDecC m + tEncC m + (blockLen (n m) (codeMinDist (C m))) ^ 2 : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨15, ?_⟩
  filter_upwards [hrow] with m hr
  obtain ⟨hk_hd, h1_hd, hcr0⟩ := computeRStepCount_le_mul_blockLen (hk m) (hG m) (hli m) hr
  set D := codeMinDist (C m)
  set d := blockLen (n m) D
  have hd_lo : 2 * n m ≤ d := (blockLen_bounds (hk m) (hG m) (hli m)).1
  have h3D_le : 3 * D ≤ d := by dsimp only [d]; rw [blockLen_def]; omega
  have hnm_le : n m + 2 ≤ 3 * d := by omega
  have hcr : computeRStepCount (k m) (rowCost m) ≤ 3 * d ^ 2 := by
    calc computeRStepCount (k m) (rowCost m)
        ≤ (n m + 2) * d := hcr0
      _ ≤ (3 * d) * d := Nat.mul_le_mul_right d hnm_le
      _ = 3 * d ^ 2 := by ring
  have hstep : decGStepCount (n m) D (k m) (tDecC m) (tEncC m) (rowCost m) ≤
      15 * (tDecC m + tEncC m + d ^ 2) := by
    have hd_sq : d ≤ d ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left d h1_hd
    have hbl : blockLen (n m) D = d := rfl
    rw [decGStepCount_def, brcStepCount_def, hbl]
    nlinarith
  rw [Real.norm_natCast, Real.norm_of_nonneg (by positivity)]
  exact_mod_cast hstep

/-! ### Reed–Muller Row-Weight Remark (`L494`) -/

/-- Remark (`L494`): in the binary Reed–Muller code `RM(r, m)`, each monomial basis element
indexed by `z ∈ reducedExponentsLE 2 r m` has Hamming weight `2 ^ (m - t)` where
`t = ∑ j, z.1 j` is the weight of its binary exponent vector. -/
theorem hammingNorm_reedMullerCodeBasis (r : ℤ) (m : ℕ)
    (z : {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m}) :
    hammingNorm ((TauCeti.reedMullerCodeBasis (ZMod 2) r m z :
      TauCeti.reedMullerCode (ZMod 2) r m) : (Fin m → ZMod 2) → ZMod 2) =
      2 ^ (m - ∑ j : Fin m, z.1 j) := by
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ z.1 j = 1
  have hz_lt : ∀ j : Fin m, z.1 j < 2 := by
    simpa [ZMod.card] using (TauCeti.mem_reducedExponentsLE_iff.mp z.2).1
  have hz_ind : z.1 = fun j ↦ if j ∈ S then 1 else 0 := by
    ext j
    have hj := hz_lt j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    interval_cases h : z.1 j <;> simp
  have hS_card : S.card = ∑ j : Fin m, z.1 j := by
    conv_rhs => rw [hz_ind]
    simp
  have hne : (TauCeti.coordOneFlat S : Set (Fin m → ZMod 2)).Nonempty := by
    rw [TauCeti.coordOneFlat_def]
    exact TauCeti.coordAffineSubspace_nonempty S 1
  rw [TauCeti.coe_reedMullerCodeBasis_apply]
  conv_lhs => rw [hz_ind]
  rw [TauCeti.monomialFun_indicator_eq_flatIndicator_coordOneFlat S,
    TauCeti.hammingNorm_flatIndicator,
    TauCeti.ncard_affineSubspace_eq_pow_finrank_direction hne,
    TauCeti.finrank_direction_coordOneFlat, hS_card]

/-- Canonical full-rank generator matrix `A` for the binary Reed–Muller code `RM(r, m)` obtained
from `TauCeti.reedMullerCodeBasis (ZMod 2) r m` via `basisEquivFullRankGeneratorMatrix`. -/
noncomputable def reedMullerGenMatrix (r : ℤ) (m : ℕ) :
    Matrix (Fin (Fintype.card {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m}))
      (Fin m → ZMod 2) (ZMod 2) :=
  (TauCeti.LinearCode.basisEquivFullRankGeneratorMatrix (TauCeti.reedMullerCode (ZMod 2) r m)
      (Fin (Fintype.card {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m}))
      ((TauCeti.reedMullerCodeBasis (ZMod 2) r m).reindex (Fintype.equivFin _))).1

lemma reedMullerGenMatrix_spec (r : ℤ) (m : ℕ) :
    (TauCeti.reedMullerCode (ZMod 2) r m).IsGeneratorMatrix (reedMullerGenMatrix r m) ∧
      LinearIndependent (ZMod 2) (reedMullerGenMatrix r m).row :=
  (TauCeti.LinearCode.basisEquivFullRankGeneratorMatrix (TauCeti.reedMullerCode (ZMod 2) r m)
      (Fin (Fintype.card {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m}))
      ((TauCeti.reedMullerCodeBasis (ZMod 2) r m).reindex (Fintype.equivFin _))).2

/-- Every row `u` of `reedMullerGenMatrix r m` has Hamming weight `2 ^ (m - t)` where
`t = ∑ j, z.1 j` is the weight of the corresponding exponent vector (`L494`). -/
theorem hammingNorm_reedMullerGenMatrix_row (r : ℤ) (m : ℕ)
    (u : Fin (Fintype.card {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m})) :
    let z := (Fintype.equivFin
      {i // i ∈ TauCeti.reducedExponentsLE (Fintype.card (ZMod 2)) r m}).symm u
    hammingNorm ((reedMullerGenMatrix r m).row u) = 2 ^ (m - ∑ j : Fin m, z.1 j) := by
  intro z
  have hrow : (reedMullerGenMatrix r m).row u =
      ((TauCeti.reedMullerCodeBasis (ZMod 2) r m z :
        TauCeti.reedMullerCode (ZMod 2) r m) : (Fin m → ZMod 2) → ZMod 2) := by
    rw [reedMullerGenMatrix, TauCeti.LinearCode.coe_basisEquivFullRankGeneratorMatrix_apply]
    ext x
    simp [Matrix.row_apply, z]
  rw [hrow]
  exact hammingNorm_reedMullerCodeBasis r m z

end Papers.arxiv_2401_15291
