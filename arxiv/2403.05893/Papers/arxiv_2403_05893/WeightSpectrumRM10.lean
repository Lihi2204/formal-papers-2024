module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyas Jain, V. Arvind Rameshwar, Navin
   Kashyap, "Estimating the Weight Enumerators of Reed-Muller Codes via Sampling",
   arXiv:2403.05893 (v1), https://arxiv.org/abs/2403.05893v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05893.GibbsAndCooling
public import Papers.arxiv_2403_05893.ReedMullerFoundations
public import Papers.arxiv_2403_05893.ReedMullerGeneratorMatrix

/-!
# Exact Weight Spectrum of `RM(10, 3)` and `RM(10, 4)` and Generator-Matrix Witnesses

This module formalizes Section IV-B (`numerics.tex:314-318`) and Tables III and IV of Appendix III
(`app-codewords.tex:2-57`) of Jain–Rameshwar–Kashyap (`arXiv:2403.05893v1`):

* Lower-weight spectrum `rmLowSpectrum m r` (`S^<_{m, r}`, weights `< 2.5 · 2^{m - r}`) and
  McEliece-divisible candidate upper-half set `rmCandUpperHalf m r` (`S̃^>_{m, r}`, weights in
  `[2.5 · 2^{m - r}, 2^{m - 1}]` divisible by `2^{⌈m / r⌉ - 1}`).
* Fast `5 + 5` variable decomposition (`Fin 10 → ZMod 2` split into `(Fin 5 → ZMod 2) ×
  (Fin 5 → ZMod 2)`) representing bilinear Boolean functions
  `p_0(x) + p_1(x) q_1(y) + p_2(x) q_2(y)` and computing exact Hamming weights over `BitVec 32`.
* Explicit degree-valid `5 + 5` bilinear witnesses certifying all `25` weights in `S̃^>_{10, 3}`
  (`{320, 328, ..., 512}`) and all `89` weights in `S̃^>_{10, 4}` (`{160, 164, ..., 512}`),
  yielding the exact lower-half spectra (`halfWeightSpectrum_10_3`, `halfWeightSpectrum_10_4`) and
  symmetrized full weight spectra (`weightSpectrum_rm_10_3`, `weightSpectrum_rm_10_4`).
* Fast `BitVec 32` block Plotkin encoder `rmEncodeWords5` and exact Hamming-weight verification of
  all `6` generator-matrix message-vector supports in Tables III (`tab:rmsp10_3`: weights `328, 480,
  512`) and IV (`tab:rmsp10_4`: weights `164, 216, 512`).

## Source correspondence

* `numerics.tex:314-318`: `rmLowSpectrum`, `rmCandUpperHalf`,
  `rmCandUpperHalf_subset_weightSpectrum_10_3`, `rmCandUpperHalf_subset_weightSpectrum_10_4`,
  `halfWeightSpectrum_10_3`, `halfWeightSpectrum_10_4`, `weightSpectrum_rm_10_3`,
  `weightSpectrum_rm_10_4`.
* `app-codewords.tex:2-57`: `supportMsg10`, `tab3_328_supp`, `tab3_480_supp`, `tab3_512_supp`,
  `tab4_164_supp`, `tab4_216_supp`, `tab4_512_supp`, and their `hammingNorm_rmEncode_*` theorems.

## Formalization Notes

* `numerics.tex:316-318`: the paper writes `S_{10, r} = S^<_{10, r} ∪ S̃^>_{10, r}` for `r = 3, 4`,
  omitting the upper-half weights `ω > 512` (`2^{m - 1} < ω ≤ 2^m`, such as `ω = 1024` from the
  all-ones codeword) obtained via `A_{10, r}(1024 - ω) = A_{10, r}(ω)` (`numerics.tex:124`,
  `numerics.tex:315`). `halfWeightSpectrum_10_3` / `halfWeightSpectrum_10_4` state the exact
  lower-half identity `S_{10, r} ∩ [0, 512] = S^<_{10, r} ∪ S̃^>_{10, r}`, and
  `weightSpectrum_rm_10_3` / `weightSpectrum_rm_10_4` include the symmetric image under
  `ω ↦ 1024 - ω`.
-/

public section

namespace Papers.arxiv_2403_05893

open Finset Matrix MvPolynomial TauCeti
open scoped BigOperators

/-! ### 1. Lower-weight and candidate upper-half weight spectra (`numerics.tex:314-318`) -/

/-- Low-weight part `S^<_{m, r} = {ω ∈ S_{m, r} | ω < 2.5 · 2^{m - r}}` of the binary
Reed–Muller weight spectrum (`numerics.tex:315`). -/
@[expose] def rmLowSpectrum (m r : ℕ) : Set ℕ :=
  {ω ∈ weightSpectrum (rmCode m r) | (ω : ℝ) < (5 / 2 : ℝ) * (2 : ℝ) ^ (m - r)}

lemma mem_rmLowSpectrum_iff {m r ω : ℕ} :
    ω ∈ rmLowSpectrum m r ↔
      ω ∈ weightSpectrum (rmCode m r) ∧ (ω : ℝ) < (5 / 2 : ℝ) * (2 : ℝ) ^ (m - r) :=
  Iff.rfl

/-- Candidate upper-half weight set
`S̃^>_{m, r} = {ω | 2.5 · 2^{m - r} ≤ ω ≤ 2^{m - 1} ∧ 2^{⌈m / r⌉ - 1} ∣ ω}`
(`numerics.tex:315`). -/
@[expose] def rmCandUpperHalf (m r : ℕ) : Set ℕ :=
  {ω | (5 / 2 : ℝ) * (2 : ℝ) ^ (m - r) ≤ (ω : ℝ) ∧ ω ≤ 2 ^ (m - 1) ∧ 2 ^ (m ⌈/⌉ r - 1) ∣ ω}

lemma mem_rmCandUpperHalf_iff {m r ω : ℕ} :
    ω ∈ rmCandUpperHalf m r ↔
      (5 / 2 : ℝ) * (2 : ℝ) ^ (m - r) ≤ (ω : ℝ) ∧ ω ≤ 2 ^ (m - 1) ∧ 2 ^ (m ⌈/⌉ r - 1) ∣ ω :=
  Iff.rfl

private lemma halfWeightSpectrum_subset_union {m r : ℕ} (hr : 1 ≤ r) (hrm : r ≤ m) :
    {ω ∈ weightSpectrum (rmCode m r) | ω ≤ 2 ^ (m - 1)} ⊆
      rmLowSpectrum m r ∪ rmCandUpperHalf m r := by
  rintro ω ⟨hω, hle⟩
  rcases lt_or_ge (ω : ℝ) ((5 / 2 : ℝ) * (2 : ℝ) ^ (m - r)) with hlt | hge
  · exact Or.inl ⟨hω, hlt⟩
  · obtain ⟨c, hc, rfl⟩ := mem_weightSpectrum_iff_exists.mp hω
    have hdvd : 2 ^ (m ⌈/⌉ r - 1) ∣ hammingNorm c :=
      (LinearCode.isDivisible_iff.mp (isDivisible_rmCode hr hrm)) c hc
    exact Or.inr ⟨hge, hle, hdvd⟩

private lemma halfWeightSpectrum_eq_union_of_subset {m r : ℕ} (hr3 : 3 ≤ r) (hrm : r ≤ m)
    (hsub : rmCandUpperHalf m r ⊆ weightSpectrum (rmCode m r)) :
    {ω ∈ weightSpectrum (rmCode m r) | ω ≤ 2 ^ (m - 1)} =
      rmLowSpectrum m r ∪ rmCandUpperHalf m r := by
  refine Set.Subset.antisymm (halfWeightSpectrum_subset_union (by omega) hrm) ?_
  rintro ω (⟨hω, hlt⟩ | hcand)
  · refine ⟨hω, ?_⟩
    have hpow_nat : 4 * 2 ^ (m - r) ≤ 2 ^ (m - 1) := by
      have hexp : (m - r) + 2 ≤ m - 1 := by omega
      have hpow2 : 2 ^ ((m - r) + 2) ≤ 2 ^ (m - 1) :=
        Nat.pow_le_pow_right (by norm_num) hexp
      have h4 : 2 ^ ((m - r) + 2) = 4 * 2 ^ (m - r) := by
        rw [pow_add]; norm_num; ring
      omega
    have hpow_real : (4 : ℝ) * (2 : ℝ) ^ (m - r) ≤ (2 ^ (m - 1) : ℕ) := by exact_mod_cast hpow_nat
    have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (m - r) := by positivity
    have hωreal : (ω : ℝ) ≤ (2 ^ (m - 1) : ℕ) := by linarith
    exact Nat.cast_le.mp hωreal
  · exact ⟨hsub hcand, hcand.2.1⟩

private lemma weightSpectrum_rmCode_eq_half_union_symm {m r : ℕ} (hm : 1 ≤ m) :
    weightSpectrum (rmCode m r) =
      {ω ∈ weightSpectrum (rmCode m r) | ω ≤ 2 ^ (m - 1)} ∪
        (fun ω ↦ 2 ^ m - ω) '' {ω ∈ weightSpectrum (rmCode m r) | ω ≤ 2 ^ (m - 1)} := by
  have hcard : Fintype.card (Fin m → ZMod 2) = 2 ^ m := by
    simp [ZMod.card]
  have hhalf : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ', two_mul]
  ext ω
  simp only [mem_weightSpectrum_iff, weightEnum_def, hcard, Set.mem_union, Set.mem_ofPred_eq,
    Set.mem_image]
  constructor
  · rintro ⟨hωle, hpos⟩
    by_cases hle : ω ≤ 2 ^ (m - 1)
    · exact Or.inl ⟨⟨hωle, hpos⟩, hle⟩
    · refine Or.inr ⟨2 ^ m - ω, ⟨⟨by omega, ?_⟩, by omega⟩, by omega⟩
      rw [rmCode_weightDistribution_symm m r hωle]
      exact hpos
  · rintro (⟨hω, _⟩ | ⟨ω', ⟨⟨hω'le, hpos'⟩, _⟩, rfl⟩)
    · exact hω
    · refine ⟨by omega, ?_⟩
      rw [rmCode_weightDistribution_symm m r hω'le]
      exact hpos'

private lemma mem_rmCandUpperHalf_10_3_iff {ω : ℕ} :
    ω ∈ rmCandUpperHalf 10 3 ↔ 320 ≤ ω ∧ ω ≤ 512 ∧ 8 ∣ ω := by
  rw [mem_rmCandUpperHalf_iff]
  have hceil : 10 ⌈/⌉ 3 = 4 := by decide
  rw [hceil]
  norm_num only [Nat.reduceSub, Nat.reducePow]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, h2, h3⟩

private lemma mem_rmCandUpperHalf_10_4_iff {ω : ℕ} :
    ω ∈ rmCandUpperHalf 10 4 ↔ 160 ≤ ω ∧ ω ≤ 512 ∧ 4 ∣ ω := by
  rw [mem_rmCandUpperHalf_iff]
  have hceil : 10 ⌈/⌉ 4 = 3 := by decide
  rw [hceil]
  norm_num only [Nat.reduceSub, Nat.reducePow]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by exact_mod_cast h1, h2, h3⟩

/-! ### 2. Fast `5 + 5` bilinear evaluation bridge on `Fin 10 → ZMod 2` -/

/-- Evaluates a square-free `5`-variable Boolean polynomial represented as a list of `5`-bit
monomial masks `ms : List (Fin 32)` at `x : Fin 5 → ZMod 2`. -/
@[expose] def polyEval5 (ms : List (Fin 32)) (x : Fin 5 → ZMod 2) : ZMod 2 :=
  (ms.map fun m ↦ ∏ i : Fin 5, if m.1.testBit i.1 then x i else 1).sum

/-- Hamming degree (number of active variables in `Fin 5`) of a `5`-bit monomial mask. -/
@[expose] def popCount5 (m : Fin 32) : ℕ :=
  ∑ i : Fin 5, if m.1.testBit i.1 then 1 else 0

/-- Maximum Hamming degree of any monomial mask in `ms : List (Fin 32)`. -/
@[expose] def degBound5 (ms : List (Fin 32)) : ℕ :=
  ms.foldl (fun acc m ↦ max acc (popCount5 m)) 0

/-- Checks that every `5`-bit monomial mask in `ms` has Hamming degree at most `d`. -/
@[expose] def degCheck5 (d : ℕ) (ms : List (Fin 32)) : Bool :=
  ms.all fun m ↦ popCount5 m ≤ d

private lemma degCheck5_of_degBound5_le {d : ℕ} {ms : List (Fin 32)}
    (h : degBound5 ms ≤ d) : degCheck5 d ms = true := by
  have hfold : ∀ (acc : ℕ) (l : List (Fin 32)),
      l.foldl (fun a m ↦ max a (popCount5 m)) acc ≤ d →
        acc ≤ d ∧ l.all (fun m ↦ popCount5 m ≤ d) = true := by
    intro acc l
    induction l generalizing acc with
    | nil => intro hacc; exact ⟨hacc, rfl⟩
    | cons m l ih =>
      simp only [List.foldl_cons, List.all_cons, Bool.and_eq_true, decide_eq_true_eq]
      intro hle
      obtain ⟨hmax, hall⟩ := ih (max acc (popCount5 m)) hle
      exact ⟨(le_max_left _ _).trans hmax, (le_max_right _ _).trans hmax, hall⟩
  exact (hfold 0 ms h).2

private noncomputable def monomPoly5 (m : Fin 32) : MvPolynomial (Fin 5) (ZMod 2) :=
  ∏ i : Fin 5, if m.1.testBit i.1 then MvPolynomial.X i else 1

private lemma totalDegree_monomPoly5_le (m : Fin 32) :
    (monomPoly5 m).totalDegree ≤ popCount5 m := by
  rw [monomPoly5, popCount5]
  refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  split_ifs
  · exact (MvPolynomial.totalDegree_X i).le
  · simp

private lemma eval_monomPoly5 (m : Fin 32) (x : Fin 5 → ZMod 2) :
    MvPolynomial.eval x (monomPoly5 m) = ∏ i : Fin 5, if m.1.testBit i.1 then x i else 1 := by
  rw [monomPoly5, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  split_ifs <;> simp

/-- Any `5`-variable mask list passing `degCheck5 d` is the evaluation of a multivariate
polynomial of total degree at most `d`. -/
theorem polyEval5_eq_evalFunc {d : ℕ} {ms : List (Fin 32)} (hdeg : degCheck5 d ms = true) :
    ∃ P : MvPolynomial (Fin 5) (ZMod 2),
      P.totalDegree ≤ d ∧ polyEval5 ms = evalFuncLinearMap (ZMod 2) 5 P := by
  induction ms with
  | nil =>
    refine ⟨0, by simp, ?_⟩
    ext x; simp [polyEval5, evalFuncLinearMap_apply]
  | cons m ms ih =>
    simp only [degCheck5, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hdeg
    obtain ⟨P, hPdeg, hPeval⟩ := ih hdeg.2
    refine ⟨monomPoly5 m + P,
      (MvPolynomial.totalDegree_add _ _).trans
        (max_le ((totalDegree_monomPoly5_le m).trans hdeg.1) hPdeg), ?_⟩
    ext x
    simp only [polyEval5, List.map_cons, List.sum_cons, map_add, evalFuncLinearMap_apply,
      eval_monomPoly5]
    rw [← evalFuncLinearMap_apply (ZMod 2) 5 P x, ← hPeval, polyEval5]

/-- Binary function on `Fin 10 → ZMod 2` defined on `(x, y) ∈ 𝔽_2^5 × 𝔽_2^5` by
`p_0(x) + p_1(x) q_1(y) + p_2(x) q_2(y)`. -/
@[expose] def bilinearWord10 (p0 p1 q1 p2 q2 : List (Fin 32)) : (Fin 10 → ZMod 2) → ZMod 2 :=
  fun z ↦
    let x : Fin 5 → ZMod 2 := fun i ↦ z ⟨i.1, by omega⟩
    let y : Fin 5 → ZMod 2 := fun i ↦ z ⟨5 + i.1, by omega⟩
    polyEval5 p0 x + polyEval5 p1 x * polyEval5 q1 y + polyEval5 p2 x * polyEval5 q2 y

/-- Degree-bounded `5 + 5` bilinear functions belong to `rmCode 10 r`. -/
theorem bilinearWord10_mem_rmCode {r d1 e1 d2 e2 : ℕ} {p0 p1 q1 p2 q2 : List (Fin 32)}
    (hdeg : (degCheck5 r p0 && degCheck5 d1 p1 && degCheck5 e1 q1 &&
      degCheck5 d2 p2 && degCheck5 e2 q2) = true)
    (h1 : d1 + e1 ≤ r) (h2 : d2 + e2 ≤ r) :
    bilinearWord10 p0 p1 q1 p2 q2 ∈ rmCode 10 r := by
  simp only [Bool.and_eq_true] at hdeg
  rcases hdeg with ⟨⟨⟨⟨hp0, hp1⟩, hq1⟩, hp2⟩, hq2⟩
  obtain ⟨P0, hP0d, hP0e⟩ := polyEval5_eq_evalFunc hp0
  obtain ⟨P1, hP1d, hP1e⟩ := polyEval5_eq_evalFunc hp1
  obtain ⟨Q1, hQ1d, hQ1e⟩ := polyEval5_eq_evalFunc hq1
  obtain ⟨P2, hP2d, hP2e⟩ := polyEval5_eq_evalFunc hp2
  obtain ⟨Q2, hQ2d, hQ2e⟩ := polyEval5_eq_evalFunc hq2
  let embL : Fin 5 → Fin 10 := fun i ↦ ⟨i.1, by omega⟩
  let embR : Fin 5 → Fin 10 := fun i ↦ ⟨5 + i.1, by omega⟩
  let P : MvPolynomial (Fin 10) (ZMod 2) :=
    MvPolynomial.rename embL P0 +
      MvPolynomial.rename embL P1 * MvPolynomial.rename embR Q1 +
      MvPolynomial.rename embL P2 * MvPolynomial.rename embR Q2
  have hPdeg : P.totalDegree ≤ r := by
    have hL0 : (MvPolynomial.rename embL P0).totalDegree ≤ r :=
      (MvPolynomial.totalDegree_rename_le embL P0).trans hP0d
    have hL1 : (MvPolynomial.rename embL P1).totalDegree ≤ d1 :=
      (MvPolynomial.totalDegree_rename_le embL P1).trans hP1d
    have hR1 : (MvPolynomial.rename embR Q1).totalDegree ≤ e1 :=
      (MvPolynomial.totalDegree_rename_le embR Q1).trans hQ1d
    have hL2 : (MvPolynomial.rename embL P2).totalDegree ≤ d2 :=
      (MvPolynomial.totalDegree_rename_le embL P2).trans hP2d
    have hR2 : (MvPolynomial.rename embR Q2).totalDegree ≤ e2 :=
      (MvPolynomial.totalDegree_rename_le embR Q2).trans hQ2d
    have hm1 : (MvPolynomial.rename embL P1 * MvPolynomial.rename embR Q1).totalDegree ≤ r :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hm2 : (MvPolynomial.rename embL P2 * MvPolynomial.rename embR Q2).totalDegree ≤ r :=
      (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le hL0 hm1)) hm2)
  refine mem_rmCode_iff_exists_eval.mpr ⟨P, hPdeg, ?_⟩
  ext z
  simp only [P, evalFuncLinearMap_apply, map_add, map_mul, MvPolynomial.eval_rename,
    bilinearWord10]
  have h0 := congrFun hP0e (z ∘ embL)
  have h1' := congrFun hP1e (z ∘ embL)
  have h2' := congrFun hQ1e (z ∘ embR)
  have h3' := congrFun hP2e (z ∘ embL)
  have h4' := congrFun hQ2e (z ∘ embR)
  simp only [evalFuncLinearMap_apply] at h0 h1' h2' h3' h4'
  rw [← h0, ← h1', ← h2', ← h3', ← h4']
  rfl

/-- Packs a boolean table `f : Fin 32 → Bool` into a `BitVec 32`. -/
@[expose] def bitVec32OfFn (f : Fin 32 → Bool) : BitVec 32 :=
  (List.finRange 32).foldl (fun acc x ↦ if f x then acc ||| (1#32 <<< x.1) else acc) 0#32

/-- Truth-table `BitVec 32` of a `5`-variable monomial mask list `ms` ordered by `x : Fin 32`. -/
@[expose] def evalBitVec32 (ms : List (Fin 32)) : BitVec 32 :=
  ms.foldl (fun acc m ↦
    acc ^^^ bitVec32OfFn fun x : Fin 32 ↦ (List.finRange 5).all fun i ↦
      !m.1.testBit i.1 || x.1.testBit i.1) 0

/-- Population count (number of set bits) of a `BitVec 32`. -/
@[expose] def pop32 (v : BitVec 32) : ℕ :=
  ∑ x : Fin 32, if v.getLsbD x.1 then 1 else 0

/-- Exact Hamming weight of `bilinearWord10 p0 p1 q1 p2 q2` computed via the `4` fiber classes of
`(evalBitVec32 q1, evalBitVec32 q2)` over `BitVec 32`. -/
@[expose] def bilinearWeight32 (p0 p1 q1 p2 q2 : List (Fin 32)) : ℕ :=
  let vp0 := evalBitVec32 p0
  let vp1 := evalBitVec32 p1
  let vp2 := evalBitVec32 p2
  let vq1 := evalBitVec32 q1
  let vq2 := evalBitVec32 q2
  pop32 (~~~vq1 &&& ~~~vq2) * pop32 vp0 +
    pop32 (vq1 &&& ~~~vq2) * pop32 (vp0 ^^^ vp1) +
    pop32 (~~~vq1 &&& vq2) * pop32 (vp0 ^^^ vp2) +
    pop32 (vq1 &&& vq2) * pop32 (vp0 ^^^ vp1 ^^^ vp2)

private lemma bitVec32_unit_getLsbD_self (x : Fin 32) :
    (1#32 <<< x.1).getLsbD x.1 = true := by
  decide +revert

private lemma bitVec32_unit_getLsbD_ne {x k : Fin 32} (hne : x ≠ k) :
    (1#32 <<< x.1).getLsbD k.1 = false := by
  rw [BitVec.getLsbD_shiftLeft]
  have hk : k.1 < 32 := k.isLt
  have hne' : x.1 ≠ k.1 := fun h ↦ hne (Fin.ext h)
  by_cases hle : x.1 ≤ k.1
  · have hsub : k.1 - x.1 ≠ 0 := by omega
    simp [hk, hsub, BitVec.getLsbD_one]
  · have hlt : k.1 < x.1 := by omega
    simp [hk, hlt]

private lemma bitVec32OfFn_foldl_getLsbD (f : Fin 32 → Bool) (xs : List (Fin 32)) (acc : BitVec 32)
    (k : Fin 32) :
    ((xs.foldl (fun a x ↦ if f x then a ||| (1#32 <<< x.1) else a) acc).getLsbD k.1) =
      (acc.getLsbD k.1 || (k ∈ xs && f k)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons]
    rw [ih]
    by_cases hxk : k = x
    · subst hxk
      by_cases hfx : f k = true
      · simp only [hfx, ↓reduceIte, BitVec.getLsbD_or, bitVec32_unit_getLsbD_self]
        simp
      · simp [hfx]
    · have hne : x ≠ k := Ne.symm hxk
      by_cases hfx : f x = true
      · simp only [hfx, ↓reduceIte, BitVec.getLsbD_or, bitVec32_unit_getLsbD_ne hne]
        simp [hxk]
      · simp [hxk, hfx]

private lemma bitVec32OfFn_getLsbD (f : Fin 32 → Bool) (k : Fin 32) :
    (bitVec32OfFn f).getLsbD k.1 = f k := by
  rw [bitVec32OfFn, bitVec32OfFn_foldl_getLsbD]
  simp

private def vecOfFin32 (k : Fin 32) : Fin 5 → ZMod 2 :=
  fun i ↦ if k.1.testBit i.1 then 1 else 0

private def fin32OfVec (x : Fin 5 → ZMod 2) : Fin 32 :=
  ⟨∑ i : Fin 5, (x i).val * 2 ^ i.1, by
    have hv : ∀ i : Fin 5, (x i).val ≤ 1 := fun i ↦ by
      have hlt : (x i).val < 2 := ZMod.val_lt (x i)
      omega
    calc ∑ i : Fin 5, (x i).val * 2 ^ i.1
        ≤ ∑ i : Fin 5, 1 * 2 ^ i.1 :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hv i)
      _ < 32 := by decide⟩

private lemma fin32OfVec_vecOfFin32 : ∀ k : Fin 32, fin32OfVec (vecOfFin32 k) = k := by
  decide

private noncomputable def equivFin32 : Fin 32 ≃ (Fin 5 → ZMod 2) :=
  Equiv.ofBijective vecOfFin32 ((Fintype.bijective_iff_injective_and_card vecOfFin32).mpr
    ⟨Function.LeftInverse.injective fin32OfVec_vecOfFin32, by simp [ZMod.card]⟩)

private noncomputable def split10Equiv : (Fin 32 × Fin 32) ≃ (Fin 10 → ZMod 2) where
  toFun p z :=
    if h : z.1 < 5 then vecOfFin32 p.1 ⟨z.1, h⟩
    else vecOfFin32 p.2 ⟨z.1 - 5, by omega⟩
  invFun z :=
    (equivFin32.symm fun i : Fin 5 ↦ z ⟨i.1, by omega⟩,
     equivFin32.symm fun i : Fin 5 ↦ z ⟨5 + i.1, by omega⟩)
  left_inv p := by
    rcases p with ⟨a, b⟩
    dsimp only
    have ha : (fun i : Fin 5 ↦
        if h : i.1 < 5 then vecOfFin32 a ⟨i.1, h⟩
        else vecOfFin32 b ⟨i.1 - 5, by omega⟩) = vecOfFin32 a := by
      ext i; simp [i.isLt]
    have hb : (fun i : Fin 5 ↦
        if h : (5 + i.1) < 5 then vecOfFin32 a ⟨5 + i.1, h⟩
        else vecOfFin32 b ⟨(5 + i.1) - 5, by omega⟩) = vecOfFin32 b := by
      ext i
      simp [show ¬ (5 + i.1 < 5) by omega]
    rw [ha, hb]
    change (equivFin32.symm (equivFin32 a), equivFin32.symm (equivFin32 b)) = (a, b)
    rw [equivFin32.symm_apply_apply, equivFin32.symm_apply_apply]
  right_inv z := by
    ext j
    by_cases hj : j.1 < 5
    · simp only [hj, ↓reduceDIte]
      exact congrFun (equivFin32.apply_symm_apply fun i : Fin 5 ↦ z ⟨i.1, by omega⟩) ⟨j.1, hj⟩
    · simp only [hj, ↓reduceDIte]
      have h := congrFun (equivFin32.apply_symm_apply fun i : Fin 5 ↦ z ⟨5 + i.1, by omega⟩)
        ⟨j.1 - 5, by omega⟩
      have hidx : (⟨5 + (j.1 - 5), by omega⟩ : Fin 10) = j := Fin.ext (by dsimp; omega)
      rwa [hidx] at h

private def zmod2Bit (b : Bool) : ZMod 2 :=
  if b then 1 else 0

private lemma zmod2Bit_xor (a b : Bool) : zmod2Bit (a ^^ b) = zmod2Bit a + zmod2Bit b := by
  cases a <;> cases b <;> decide

private lemma zmod2Bit_and (a b : Bool) : zmod2Bit (a && b) = zmod2Bit a * zmod2Bit b := by
  cases a <;> cases b <;> decide

private lemma zmod2Bit_ne_zero_iff (b : Bool) : zmod2Bit b ≠ 0 ↔ b = true := by
  cases b <;> decide

private lemma zmod2Bit_monomBit (m x : Fin 32) :
    zmod2Bit ((bitVec32OfFn fun y : Fin 32 ↦ (List.finRange 5).all fun i ↦
      !m.1.testBit i.1 || y.1.testBit i.1).getLsbD x.1) =
    ∏ i : Fin 5, if m.1.testBit i.1 then vecOfFin32 x i else 1 := by
  simp only [bitVec32OfFn_getLsbD]
  by_cases hall : ∀ i : Fin 5, m.1.testBit i.1 = false ∨ x.1.testBit i.1 = true
  · have htrue : ((List.finRange 5).all fun i ↦ !m.1.testBit i.1 || x.1.testBit i.1) = true := by
      rw [List.all_eq_true]
      intro i _
      rcases hall i with hm | hx
      · simp [hm]
      · simp [hx]
    rw [htrue]
    symm
    refine Finset.prod_eq_one fun i _ ↦ ?_
    rcases hall i with hm | hx
    · simp [hm]
    · simp [vecOfFin32, hx]
  · push Not at hall
    rcases hall with ⟨i₀, hm0, hx0⟩
    have hm1 : m.1.testBit i₀.1 = true := Bool.eq_true_of_not_eq_false hm0
    have hx1 : x.1.testBit i₀.1 = false := Bool.eq_false_of_not_eq_true hx0
    have hfalse : ((List.finRange 5).all fun i ↦ !m.1.testBit i.1 || x.1.testBit i.1) = false := by
      rw [Bool.eq_false_iff]
      intro h
      rw [List.all_eq_true] at h
      have hi := h i₀ (List.mem_finRange i₀)
      simp [hm1, hx1] at hi
    rw [hfalse]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [vecOfFin32, hm1, hx1])

private lemma zmod2Bit_foldl_evalBitVec32 (ms : List (Fin 32)) (acc : BitVec 32) (x : Fin 32) :
    zmod2Bit ((ms.foldl (fun a m ↦
      a ^^^ bitVec32OfFn fun y : Fin 32 ↦ (List.finRange 5).all fun i ↦
        !m.1.testBit i.1 || y.1.testBit i.1) acc).getLsbD x.1) =
    zmod2Bit (acc.getLsbD x.1) + polyEval5 ms (vecOfFin32 x) := by
  induction ms generalizing acc with
  | nil => simp [polyEval5]
  | cons m ms ih =>
    simp only [List.foldl_cons, polyEval5, List.map_cons, List.sum_cons]
    rw [ih, BitVec.getLsbD_xor, zmod2Bit_xor, zmod2Bit_monomBit, add_assoc]
    rfl

private lemma zmod2Bit_evalBitVec32 (ms : List (Fin 32)) (x : Fin 32) :
    zmod2Bit ((evalBitVec32 ms).getLsbD x.1) = polyEval5 ms (vecOfFin32 x) := by
  rw [evalBitVec32, zmod2Bit_foldl_evalBitVec32]
  simp [zmod2Bit]

private lemma fiber_weight_step (b0 b1 b2 q1 q2 : Bool) :
    (if (b0 ^^ (b1 && q1) ^^ (b2 && q2)) = true then (1 : ℕ) else 0) =
      (if (!q1 && !q2) = true then 1 else 0) * (if b0 = true then 1 else 0) +
        (if (q1 && !q2) = true then 1 else 0) * (if (b0 ^^ b1) = true then 1 else 0) +
        (if (!q1 && q2) = true then 1 else 0) * (if (b0 ^^ b2) = true then 1 else 0) +
        (if (q1 && q2) = true then 1 else 0) * (if (b0 ^^ b1 ^^ b2) = true then 1 else 0) := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases q1 <;> cases q2 <;> decide

/-- Exact Hamming-weight identity between `bilinearWord10` on `Fin 10 → ZMod 2` and the
`32`-bit truth-table formula `bilinearWeight32`. -/
theorem hammingNorm_bilinearWord10_eq_bilinearWeight32 (p0 p1 q1 p2 q2 : List (Fin 32)) :
    hammingNorm (bilinearWord10 p0 p1 q1 p2 q2) = bilinearWeight32 p0 p1 q1 p2 q2 := by
  let vp0 := evalBitVec32 p0
  let vp1 := evalBitVec32 p1
  let vp2 := evalBitVec32 p2
  let vq1 := evalBitVec32 q1
  let vq2 := evalBitVec32 q2
  have hpoint : ∀ (a b : Fin 32),
      (if bilinearWord10 p0 p1 q1 p2 q2 (split10Equiv (a, b)) ≠ 0 then (1 : ℕ) else 0) =
      if (vp0.getLsbD a.1 ^^ (vp1.getLsbD a.1 && vq1.getLsbD b.1) ^^
        (vp2.getLsbD a.1 && vq2.getLsbD b.1)) = true then 1 else 0 := by
    intro a b
    have hx : (fun i : Fin 5 ↦ split10Equiv (a, b) ⟨i.1, by omega⟩) = vecOfFin32 a := by
      ext i; simp [split10Equiv]
    have hy : (fun i : Fin 5 ↦ split10Equiv (a, b) ⟨5 + i.1, by omega⟩) = vecOfFin32 b := by
      ext i; simp [split10Equiv]
    have heval : bilinearWord10 p0 p1 q1 p2 q2 (split10Equiv (a, b)) =
        zmod2Bit (vp0.getLsbD a.1 ^^ (vp1.getLsbD a.1 && vq1.getLsbD b.1) ^^
          (vp2.getLsbD a.1 && vq2.getLsbD b.1)) := by
      dsimp only [bilinearWord10]
      rw [hx, hy, ← zmod2Bit_evalBitVec32 p0 a, ← zmod2Bit_evalBitVec32 p1 a,
        ← zmod2Bit_evalBitVec32 q1 b, ← zmod2Bit_evalBitVec32 p2 a, ← zmod2Bit_evalBitVec32 q2 b]
      simp only [zmod2Bit_xor, zmod2Bit_and, vp0, vp1, vp2, vq1, vq2]
    rw [heval]
    simp only [zmod2Bit_ne_zero_iff]
  rw [hammingNorm, Finset.card_filter,
    ← Equiv.sum_comp split10Equiv (fun z ↦ if bilinearWord10 p0 p1 q1 p2 q2 z ≠ 0 then 1 else 0),
    Fintype.sum_prod_type]
  simp_rw [hpoint, fiber_weight_step, Finset.sum_add_distrib]
  have hsum1 : (∑ a : Fin 32, ∑ b : Fin 32,
      (if (!vq1.getLsbD b.1 && !vq2.getLsbD b.1) = true then 1 else 0) *
        (if vp0.getLsbD a.1 = true then 1 else 0)) =
      pop32 (~~~vq1 &&& ~~~vq2) * pop32 vp0 := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun b _ ↦ ?_) rfl
    simp [b.isLt]
  have hsum2 : (∑ a : Fin 32, ∑ b : Fin 32,
      (if (vq1.getLsbD b.1 && !vq2.getLsbD b.1) = true then 1 else 0) *
        (if (vp0.getLsbD a.1 ^^ vp1.getLsbD a.1) = true then 1 else 0)) =
      pop32 (vq1 &&& ~~~vq2) * pop32 (vp0 ^^^ vp1) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun b _ ↦ ?_) (Finset.sum_congr rfl fun a _ ↦ ?_)
    · simp [b.isLt]
    · simp [a.isLt]
  have hsum3 : (∑ a : Fin 32, ∑ b : Fin 32,
      (if (!vq1.getLsbD b.1 && vq2.getLsbD b.1) = true then 1 else 0) *
        (if (vp0.getLsbD a.1 ^^ vp2.getLsbD a.1) = true then 1 else 0)) =
      pop32 (~~~vq1 &&& vq2) * pop32 (vp0 ^^^ vp2) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun b _ ↦ ?_) (Finset.sum_congr rfl fun a _ ↦ ?_)
    · simp [b.isLt]
    · simp [a.isLt]
  have hsum4 : (∑ a : Fin 32, ∑ b : Fin 32,
      (if (vq1.getLsbD b.1 && vq2.getLsbD b.1) = true then 1 else 0) *
        (if (vp0.getLsbD a.1 ^^ vp1.getLsbD a.1 ^^ vp2.getLsbD a.1) = true then 1 else 0)) =
      pop32 (vq1 &&& vq2) * pop32 (vp0 ^^^ vp1 ^^^ vp2) := by
    simp_rw [← Finset.sum_mul]
    rw [← Finset.mul_sum]
    refine congrArg₂ (· * ·) (Finset.sum_congr rfl fun b _ ↦ ?_) (Finset.sum_congr rfl fun a _ ↦ ?_)
    · simp [b.isLt]
    · simp [a.isLt]
  rw [hsum1, hsum2, hsum3, hsum4]
  rfl

/-- Certifies `ω ∈ weightSpectrum (rmCode 10 r)` from a degree-valid `5 + 5` bilinear witness
whose `bilinearWeight32` equals `ω`. -/
theorem witness_mem_weightSpectrum {r ω : ℕ} {p0 p1 q1 p2 q2 : List (Fin 32)}
    (hchk : (decide (degBound5 p0 ≤ r) &&
      decide (degBound5 p1 + degBound5 q1 ≤ r) &&
      decide (degBound5 p2 + degBound5 q2 ≤ r) &&
      (bilinearWeight32 p0 p1 q1 p2 q2 == ω)) = true) :
    ω ∈ weightSpectrum (rmCode 10 r) := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hchk
  rcases hchk with ⟨⟨⟨hd0, hd1⟩, hd2⟩, hwt⟩
  have hdeg : (degCheck5 r p0 && degCheck5 (degBound5 p1) p1 && degCheck5 (degBound5 q1) q1 &&
      degCheck5 (degBound5 p2) p2 && degCheck5 (degBound5 q2) q2) = true := by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨⟨degCheck5_of_degBound5_le hd0, degCheck5_of_degBound5_le le_rfl⟩,
      degCheck5_of_degBound5_le le_rfl⟩, degCheck5_of_degBound5_le le_rfl⟩,
      degCheck5_of_degBound5_le le_rfl⟩
  exact mem_weightSpectrum_iff_exists.mpr
    ⟨bilinearWord10 p0 p1 q1 p2 q2, bilinearWord10_mem_rmCode hdeg hd1 hd2,
      (hammingNorm_bilinearWord10_eq_bilinearWeight32 p0 p1 q1 p2 q2).trans hwt⟩

/-! ### 3. Exact weight spectrum of `RM(10, 3)` and `RM(10, 4)` (`numerics.tex:316-318`) -/

private abbrev BilinearWitness10 :=
  ℕ × List (Fin 32) × List (Fin 32) × List (Fin 32) × List (Fin 32) × List (Fin 32)

private def rm10r3Witnesses : List BilinearWitness10 :=
  [(320, [5, 13, 18, 20, 22, 24, 25, 26], [5, 6, 8, 9, 16, 17, 20], [], [16], [8, 9, 18, 20, 24]),
   (328, [7, 8, 12, 14, 18], [5, 8, 18], [16], [0, 2, 4, 8, 16], [1, 4, 5, 6, 9, 16, 18]),
   (336, [8, 9, 10, 12, 25], [3, 4, 5, 6, 8, 17, 20, 24], [0, 1, 4, 8, 16], [2, 16], [18, 20, 24]),
   (344, [6, 9, 19, 25, 26], [1, 3, 5, 6, 9], [16], [2], [1, 4, 5, 6, 9, 16, 18]),
   (352, [4, 6, 7, 13], [0, 1, 4, 5, 6, 9, 17, 18, 24], [], [1, 16], [8, 9, 18, 20, 24]),
   (360, [8, 9, 10, 12, 25], [3, 4, 5, 6, 8, 17, 20, 24], [16], [2, 16], [1, 4, 5, 6, 9, 16, 18]),
   (368, [1, 3, 7, 13, 19, 20, 22, 24, 25, 26], [1, 2], [], [1, 2, 4], [8, 9, 18, 20, 24]),
   (376, [5, 13, 18, 20, 22, 24, 25, 26], [5, 6, 8, 9, 16, 17, 20],
    [1, 2, 4], [16], [1, 3, 4, 6, 8, 12, 18]),
   (384, [2, 5, 11, 18, 19, 21, 22, 26], [3, 10, 16, 17, 24], [], [4, 16], [8, 9, 18, 20, 24]),
   (392, [5, 13, 18, 20, 22, 24, 25, 26], [5, 6, 8, 9, 16, 17, 20],
    [16], [16], [1, 4, 5, 6, 9, 16, 18]),
   (400, [5, 13, 18, 20, 22, 24, 25, 26], [5, 6, 8, 9, 16, 17, 20],
    [0, 1, 4, 8, 16], [16], [18, 20, 24]),
   (408, [3, 5, 6, 7, 12, 17, 19, 25], [2, 3, 6, 9, 10, 12, 17, 18, 20],
    [1, 2, 4], [1, 2, 8, 16], [1, 3, 4, 6, 8, 12, 18]),
   (416, [1, 3, 7, 13, 19, 20, 22, 24, 25, 26], [1, 2], [0, 1, 4, 8, 16], [1, 2, 4], [18, 20, 24]),
   (424, [3, 4, 5, 8, 10, 16, 19, 21, 22, 24, 25], [0, 2, 3, 5, 12, 16, 24],
    [1, 16], [1], [6, 8, 17, 20, 24]),
   (432, [1, 3, 7, 13, 19, 20, 22, 24, 25, 26], [1, 2], [0, 1, 2, 4], [1, 2, 4], [1, 2, 6, 9]),
   (440, [0, 2, 3, 4, 6, 8, 10, 24, 26, 28], [0, 2, 5, 6, 12, 17, 20],
    [0, 1, 2], [2, 4, 16], [0, 6, 12, 17]),
   (448, [1, 3, 7, 13, 19, 20, 22, 24, 25, 26], [1, 2],
    [1, 2, 4], [1, 2, 4], [1, 3, 4, 6, 8, 12, 18]),
   (456, [0, 2, 3, 4, 6, 8, 10, 24, 26, 28], [0, 2, 5, 6, 12, 17, 20],
    [1, 2, 4], [2, 4, 16], [1, 3, 4, 6, 8, 12, 18]),
   (464, [1, 3, 7, 13, 19, 20, 22, 24, 25, 26], [1, 2], [0, 1, 2], [1, 2, 4], [0, 6, 12, 17]),
   (472, [2, 7, 12, 16, 17, 20, 25], [2, 5, 17], [0, 1, 2], [2, 4], [0, 6, 12, 17]),
   (480, [2, 7, 12, 16, 17, 20, 25], [2, 5, 17], [0, 1, 2, 4], [2, 4], [1, 2, 6, 9]),
   (488, [2, 7, 12, 16, 17, 20, 25], [2, 5, 17], [1, 2, 4], [2, 4], [1, 3, 4, 6, 8, 12, 18]),
   (496, [1, 3, 7, 13, 19, 20, 22, 24, 25, 26], [1, 2], [0], [1, 2, 4], [1, 3, 5, 6, 10, 12, 24]),
   (504, [8, 17, 18, 19, 24, 25], [0, 2, 4, 6, 9, 24], [16], [1, 16], [1, 4, 5, 6, 9, 16, 18]),
   (512, [0, 1, 7, 8, 10, 11, 12, 20, 21, 28], [3, 4, 5, 9, 12, 24],
    [0, 1, 4, 8, 16], [0], [18, 20, 24])]

private def rm10r4Witnesses : List BilinearWitness10 :=
  [(160, [], [24, 26, 28], [], [8, 4, 0], [9, 18, 22, 5]),
   (164, [23], [26], [1, 0, 4, 2, 8], [8, 1, 0, 2], [26, 17, 19, 28]),
   (168, [], [24, 26, 28], [8, 1, 2, 16], [8, 4, 0], [18, 28, 16, 17]),
   (172, [23], [26], [1, 4, 8, 16], [8, 1, 0, 2], [19, 14, 11]),
   (176, [], [24, 26, 28], [4], [8, 4, 0], [3]),
   (180, [27], [9, 8, 14, 12, 26], [1, 0, 4, 2, 8], [2, 4, 1, 8], [26, 17, 19, 28]),
   (184, [], [24, 26, 28], [0, 16, 2], [8, 4, 0], [24, 11]),
   (188, [27, 13], [], [1, 4, 8, 16], [4, 1, 16, 0], [19, 14, 11]),
   (192, [], [24, 26, 28], [8], [8, 4, 0], [28, 26, 6, 7, 12, 24]),
   (196, [29], [21, 17], [1, 0, 4, 2, 8], [0, 4, 16, 1, 2, 8], [26, 17, 19, 28]),
   (200, [], [24, 26, 28], [0, 2, 8, 16, 1], [8, 4, 0], [7, 18, 26, 17, 10, 21]),
   (204, [23], [7], [], [2, 8, 16, 0, 4], [9, 18, 22, 5]),
   (208, [], [24, 26, 28], [4, 2, 16, 8, 1, 0], [8, 4, 0], [11, 5, 20]),
   (212, [29], [6, 3, 21, 14], [1, 0, 4, 2, 8], [2], [26, 17, 19, 28]),
   (216, [], [11, 10, 12, 7, 26, 13],
    [0, 2, 8, 16, 1], [8, 2, 4, 16, 0, 1], [7, 18, 26, 17, 10, 21]),
   (220, [13, 15, 23], [9], [1, 4, 8, 16], [8, 0, 1, 2], [19, 14, 11]),
   (224, [12], [21, 14, 13], [0, 8, 1, 16], [0, 1], []),
   (228, [13, 15, 23], [9], [], [8, 0, 1, 2], [9, 18, 22, 5]),
   (232, [], [24, 26, 28], [1, 8, 4, 0], [8, 4, 0], [3, 22, 21]),
   (236, [23, 22], [12, 22], [1, 4, 8, 16], [2, 1, 8], [19, 14, 11]),
   (240, [], [17, 14, 7], [1, 4, 8, 16], [0, 1, 8, 16, 2, 4], [19, 14, 11]),
   (244, [29], [6, 3, 21, 14], [1, 4, 8, 16], [2], [19, 14, 11]),
   (248, [], [24, 26, 28], [2], [8, 4, 0], [9, 17, 26, 6, 14]),
   (252, [6, 30], [22], [1, 4, 8, 16], [0, 1], [19, 14, 11]),
   (256, [2, 10, 7, 11], [28, 19], [], [0], []),
   (260, [23], [7], [4, 0, 8, 16], [2, 8, 16, 0, 4], [21, 19, 1, 12, 7]),
   (264, [12], [21, 14, 13], [2, 0], [0, 1], [13]),
   (268, [13, 15, 23], [9], [], [8, 0, 1, 2], [24, 9, 21, 19, 22]),
   (272, [], [24, 26, 28], [8], [8, 4, 0], [8, 18]),
   (276, [23, 22], [12, 22], [0, 2, 8, 16, 1], [2, 1, 8], [7, 18, 26, 17, 10, 21]),
   (280, [12], [21, 14, 13], [1, 4, 8, 16], [0, 1], [19, 14, 11]),
   (284, [3, 29, 23, 27], [5, 11], [1, 4, 8, 16], [2, 0, 16, 8, 4], [19, 14, 11]),
   (288, [2, 10, 7, 11], [28, 19], [0, 8, 1, 16], [0], []),
   (292, [9, 30, 25], [5, 22, 25, 7, 2, 11], [], [2, 1, 16, 4], [9, 18, 22, 5]),
   (296, [12], [21, 14, 13], [0, 16, 2], [0, 1], [24, 11]),
   (300, [25, 27], [8], [8], [4, 2, 16, 8, 0], [28, 26, 6, 7, 12, 24]),
   (304, [12], [21, 14, 13], [4], [0, 1], [3]),
   (308, [3, 11, 15], [5, 14, 7], [1, 4, 8, 16], [1, 0, 4, 2, 8, 16], [19, 14, 11]),
   (312, [12], [21, 14, 13], [8, 1, 2, 16], [0, 1], [18, 28, 16, 17]),
   (316, [19, 27, 6], [16, 5, 19, 6, 1, 12], [], [1, 4, 2, 0], [9, 18, 22, 5]),
   (320, [2, 10, 7, 11], [28, 19], [], [0], [21]),
   (324, [25, 27], [8], [0, 2, 8, 16, 1], [4, 2, 16, 8, 0], [7, 18, 26, 17, 10, 21]),
   (328, [12], [21, 14, 13], [0, 2, 8, 16, 1], [0, 1], [7, 18, 26, 17, 10, 21]),
   (332, [9, 30, 25], [5, 22, 25, 7, 2, 11], [], [2, 1, 16, 4], [24, 9, 21, 19, 22]),
   (336, [12], [21, 14, 13], [], [0, 1], [9, 18, 22, 5]),
   (340, [19, 27, 6], [16, 5, 19, 6, 1, 12], [], [1, 4, 2, 0], [24, 9, 21, 19, 22]),
   (344, [2, 10, 7, 11], [28, 19], [2, 0], [0], [13]),
   (348, [25, 27], [8], [4, 2, 16, 8, 1, 0], [4, 2, 16, 8, 0], [11, 5, 20]),
   (352, [12], [21, 14, 13], [], [0, 1], [10, 20, 17]),
   (356, [30, 28, 3], [26, 6, 12, 11], [1, 4, 8, 16], [2, 4, 0, 8, 1, 16], [19, 14, 11]),
   (360, [12], [21, 14, 13], [4, 0, 8, 16], [0, 1], [21, 19, 1, 12, 7]),
   (364, [19, 27, 6], [16, 5, 19, 6, 1, 12], [], [1, 4, 2, 0], [4, 9, 13, 18]),
   (368, [2, 10, 7, 11], [28, 19], [1, 0, 4, 2, 8], [0], [26, 17, 19, 28]),
   (372, [9, 30, 25], [5, 22, 25, 7, 2, 11], [], [2, 1, 16, 4], [4, 9, 13, 18]),
   (376, [2, 10, 7, 11], [28, 19], [1, 4, 8, 16], [0], [19, 14, 11]),
   (380, [30, 28, 3], [26, 6, 12, 11], [], [2, 4, 0, 8, 1, 16], [9, 18, 22, 5]),
   (384, [4, 17, 6], [2], [], [2], []),
   (388, [9, 30, 25], [5, 22, 25, 7, 2, 11], [8], [2, 1, 16, 4], [28, 26, 6, 7, 12, 24]),
   (392, [2, 10, 7, 11], [28, 19], [8, 1, 2, 16], [0], [18, 28, 16, 17]),
   (396, [9, 30, 25], [5, 22, 25, 7, 2, 11], [1, 0, 4, 2, 8], [2, 1, 16, 4], [26, 17, 19, 28]),
   (400, [2, 10, 7, 11], [28, 19], [4], [0], [3]),
   (404, [30, 28, 3], [26, 6, 12, 11], [4, 0, 8, 16], [2, 4, 0, 8, 1, 16], [21, 19, 1, 12, 7]),
   (408, [2, 10, 7, 11], [28, 19], [0, 16, 2], [0], [24, 11]),
   (412, [19, 27, 6], [16, 5, 19, 6, 1, 12], [8], [1, 4, 2, 0], [28, 26, 6, 7, 12, 24]),
   (416, [4, 17, 6], [2], [1], [2], [1, 26]),
   (420, [19, 27, 6], [16, 5, 19, 6, 1, 12], [2], [1, 4, 2, 0], [9, 17, 26, 6, 14]),
   (424, [2, 10, 7, 11], [28, 19], [0, 2, 8, 16, 1], [0], [7, 18, 26, 17, 10, 21]),
   (428, [30, 28, 3], [26, 6, 12, 11], [], [2, 4, 0, 8, 1, 16], [4, 9, 13, 18]),
   (432, [2, 10, 7, 11], [28, 19], [4, 2, 16, 8, 1, 0], [0], [11, 5, 20]),
   (436, [19, 27, 6], [16, 5, 19, 6, 1, 12], [1, 4, 8, 16], [1, 4, 2, 0], [19, 14, 11]),
   (440, [], [26, 1, 0, 28], [2], [1], [9, 17, 26, 6, 14]),
   (444, [19, 27, 6], [16, 5, 19, 6, 1, 12], [4, 2, 16, 8, 1, 0], [1, 4, 2, 0], [11, 5, 20]),
   (448, [4, 17, 6], [2], [], [2], [26, 22, 28]),
   (452, [30, 28, 3], [26, 6, 12, 11], [8, 1, 16], [2, 4, 0, 8, 1, 16], [17, 0, 14, 26]),
   (456, [2, 10, 7, 11], [28, 19], [1, 8, 4, 0], [0], [3, 22, 21]),
   (460, [19, 27, 6], [16, 5, 19, 6, 1, 12], [16, 1, 4], [1, 4, 2, 0], [11, 4, 18, 0, 28]),
   (464, [4, 17, 6], [2], [], [2], [9, 18, 22, 5]),
   (468, [29, 11, 23, 16], [4], [], [2, 1], [9, 18, 22, 5]),
   (472, [2, 10, 7, 11], [28, 19], [2], [0], [9, 17, 26, 6, 14]),
   (476, [29, 11, 23, 16], [4], [], [2, 1], [24, 9, 21, 19, 22]),
   (480, [4, 17, 6], [2], [4, 8, 16, 0], [2], [2, 8, 16, 24, 22, 28]),
   (484, [29, 11, 23, 16], [4], [], [2, 1], [4, 9, 13, 18]),
   (488, [2, 10, 7, 11], [28, 19], [4, 0, 8, 16], [0], [21, 19, 1, 12, 7]),
   (492, [5, 29, 2, 3], [16, 26, 28], [1, 4, 8, 16], [1, 2, 16, 0, 4, 8], [19, 14, 11]),
   (496, [4, 17, 6], [2], [], [2], [24, 9, 21, 19, 22]),
   (500, [29, 11, 23, 16], [4], [8], [2, 1], [28, 26, 6, 7, 12, 24]),
   (504, [2, 10, 7, 11], [28, 19], [4, 8, 16, 0], [0], [2, 8, 16, 24, 22, 28]),
   (508, [29, 11, 23, 16], [4], [0, 2, 8, 16, 1], [2, 1], [7, 18, 26, 17, 10, 21]),
   (512, [4, 17, 6], [2], [1, 4], [2], [1, 2, 18, 3, 11])]

private def checkBilinearWitness10 (r : ℕ) (w : BilinearWitness10) : Bool :=
  decide (degBound5 w.2.1 ≤ r) &&
    decide (degBound5 w.2.2.1 + degBound5 w.2.2.2.1 ≤ r) &&
    decide (degBound5 w.2.2.2.2.1 + degBound5 w.2.2.2.2.2 ≤ r) &&
    (bilinearWeight32 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 == w.1)

private theorem rm10r3Witnesses_valid :
    rm10r3Witnesses.all (checkBilinearWitness10 3) = true := by
  decide

private theorem rm10r3Witnesses_cover :
    (List.range 25).all (fun k ↦ rm10r3Witnesses.any fun w ↦ w.1 == 320 + 8 * k) = true := by
  decide

private theorem rm10r4Witnesses_valid :
    rm10r4Witnesses.all (checkBilinearWitness10 4) = true := by
  decide

private theorem rm10r4Witnesses_cover :
    (List.range 89).all (fun k ↦ rm10r4Witnesses.any fun w ↦ w.1 == 160 + 4 * k) = true := by
  decide

/-- Every candidate weight in `S̃^>_{10, 3} = {320, 328, ..., 512}` belongs to the weight spectrum
of `RM(10, 3)` (`numerics.tex:316-318`). -/
theorem rmCandUpperHalf_subset_weightSpectrum_10_3 :
    rmCandUpperHalf 10 3 ⊆ weightSpectrum (rmCode 10 3) := by
  intro ω hω
  rcases mem_rmCandUpperHalf_10_3_iff.mp hω with ⟨hlo, hhi, hdvd⟩
  obtain ⟨q, rfl⟩ := hdvd
  have hk_lt : q - 40 < 25 := by omega
  have hcov := List.all_eq_true.mp rm10r3Witnesses_cover (q - 40) (List.mem_range.mpr hk_lt)
  obtain ⟨w, hw_mem, hw_eq⟩ := List.any_eq_true.mp hcov
  have hval := List.all_eq_true.mp rm10r3Witnesses_valid w hw_mem
  have hw1 : w.1 = 8 * q := by
    have hbeq := beq_iff_eq.mp hw_eq
    omega
  rw [← hw1]
  exact witness_mem_weightSpectrum hval

/-- Every candidate weight in `S̃^>_{10, 4} = {160, 164, ..., 512}` belongs to the weight spectrum
of `RM(10, 4)` (`numerics.tex:316-318`). -/
theorem rmCandUpperHalf_subset_weightSpectrum_10_4 :
    rmCandUpperHalf 10 4 ⊆ weightSpectrum (rmCode 10 4) := by
  intro ω hω
  rcases mem_rmCandUpperHalf_10_4_iff.mp hω with ⟨hlo, hhi, hdvd⟩
  obtain ⟨q, rfl⟩ := hdvd
  have hk_lt : q - 40 < 89 := by omega
  have hcov := List.all_eq_true.mp rm10r4Witnesses_cover (q - 40) (List.mem_range.mpr hk_lt)
  obtain ⟨w, hw_mem, hw_eq⟩ := List.any_eq_true.mp hcov
  have hval := List.all_eq_true.mp rm10r4Witnesses_valid w hw_mem
  have hw1 : w.1 = 4 * q := by
    have hbeq := beq_iff_eq.mp hw_eq
    omega
  rw [← hw1]
  exact witness_mem_weightSpectrum hval

/-- Lower-half weight spectrum identity `S_{10, 3} ∩ [0, 512] = S^<_{10, 3} ∪ S̃^>_{10, 3}`
(`numerics.tex:316-318`). -/
theorem halfWeightSpectrum_10_3 :
    {ω ∈ weightSpectrum (rmCode 10 3) | ω ≤ 512} =
      rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3 :=
  halfWeightSpectrum_eq_union_of_subset (by omega) (by omega)
    rmCandUpperHalf_subset_weightSpectrum_10_3

/-- Lower-half weight spectrum identity `S_{10, 4} ∩ [0, 512] = S^<_{10, 4} ∪ S̃^>_{10, 4}`
(`numerics.tex:316-318`). -/
theorem halfWeightSpectrum_10_4 :
    {ω ∈ weightSpectrum (rmCode 10 4) | ω ≤ 512} =
      rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4 :=
  halfWeightSpectrum_eq_union_of_subset (by omega) (by omega)
    rmCandUpperHalf_subset_weightSpectrum_10_4

/-- Repaired full weight spectrum of `RM(10, 3)` including the symmetric upper half `ω ↦ 1024 - ω`
(`numerics.tex:124, 315-318`). -/
theorem weightSpectrum_rm_10_3 :
    weightSpectrum (rmCode 10 3) =
      (rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3) ∪
        (fun ω ↦ 1024 - ω) '' (rmLowSpectrum 10 3 ∪ rmCandUpperHalf 10 3) := by
  have hsym := weightSpectrum_rmCode_eq_half_union_symm (m := 10) (r := 3) (by omega)
  norm_num only [Nat.reduceSub, Nat.reducePow] at hsym
  rw [hsym, halfWeightSpectrum_10_3]

/-- Repaired full weight spectrum of `RM(10, 4)` including the symmetric upper half `ω ↦ 1024 - ω`
(`numerics.tex:124, 315-318`). -/
theorem weightSpectrum_rm_10_4 :
    weightSpectrum (rmCode 10 4) =
      (rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4) ∪
        (fun ω ↦ 1024 - ω) '' (rmLowSpectrum 10 4 ∪ rmCandUpperHalf 10 4) := by
  have hsym := weightSpectrum_rmCode_eq_half_union_symm (m := 10) (r := 4) (by omega)
  norm_num only [Nat.reduceSub, Nat.reducePow] at hsym
  rw [hsym, halfWeightSpectrum_10_4]

/-! ### 4. Fast `BitVec 32` block Plotkin encoder and Tables III & IV (`app-codewords.tex:2-57`) -/

private def rmDimNat : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ => 1
  | m + 1, r + 1 =>
    if m + 1 ≤ r + 1 then 1 <<< (m + 1)
    else rmDimNat m (r + 1) + rmDimNat m r

private lemma rmDimNat_eq : ∀ m r : ℕ, rmDimNat m r = rmDim m r
  | m, 0 => by simp [rmDimNat, rmDim_zero_right]
  | 0, _ + 1 => (rmDim_zero_left _).symm
  | m + 1, r + 1 => by
    simp only [rmDimNat]
    split_ifs with hmr
    · rw [Nat.one_shiftLeft, rmDim_eq_self_of_le hmr]
    · rw [rmDimNat_eq m (r + 1), rmDimNat_eq m r, rmDim_succ_succ]

private def localRowSplitEquiv (m r : ℕ) :
    Fin (rmDim m (r + 1)) ⊕ Fin (rmDim m r) ≃ Fin (rmDim (m + 1) (r + 1)) :=
  finSumFinEquiv.trans (finCongr (rmDim_succ_succ m r).symm)

private def rmEvalBit : (m r mask off j : ℕ) → Bool
  | 0, _, mask, off, _ => mask.testBit off
  | m + 1, r, mask, off, j =>
    if r == 0 then mask.testBit off
    else if m + 1 ≤ r then mask.testBit (off + j)
    else
      let half := 1 <<< m
      if j < half then
        rmEvalBit m r mask off j
      else
        rmEvalBit m r mask off (j - half) ^^
          rmEvalBit m (r - 1) mask (off + rmDimNat m r) (j - half)

private lemma rmEvalBit_eq_vecMul :
    ∀ (m r mask off : ℕ) (j : Fin (2 ^ m)),
      zmod2Bit (rmEvalBit m r mask off j.1) =
        ((fun i : Fin (rmDim m r) ↦ zmod2Bit (mask.testBit (off + i.1))) ᵥ* rmGenMatrix m r) j
  | 0, r, mask, off, j => by
    simp only [rmEvalBit, Matrix.vecMul, dotProduct]
    let z : Fin (rmDim 0 r) := ⟨0, rmDim_pos 0 r⟩
    have huniv : (Finset.univ : Finset (Fin (rmDim 0 r))) = {z} := by
      ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
      exact Nat.lt_one_iff.mp (by simpa [rmDim_zero_left] using i.isLt)
    rw [huniv, Finset.sum_singleton, rmGenMatrix_zero_left, mul_one]
    simp [z]
  | m + 1, r, mask, off, j => by
    by_cases hr0 : r = 0
    · subst hr0
      simp only [rmEvalBit, beq_self_eq_true, ↓reduceIte, Matrix.vecMul, dotProduct]
      let z : Fin (rmDim (m + 1) 0) := ⟨0, rmDim_pos (m + 1) 0⟩
      have huniv : (Finset.univ : Finset (Fin (rmDim (m + 1) 0))) = {z} := by
        ext i; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff, Fin.ext_iff]
        exact Nat.lt_one_iff.mp (by simpa using i.isLt)
      rw [huniv, Finset.sum_singleton, rmGenMatrix_zero_right, mul_one]
      simp [z]
    · by_cases hmr : m + 1 ≤ r
      · have hrbeq : (r == 0) = false := beq_eq_false_iff_ne.mpr hr0
        simp only [rmEvalBit, hrbeq, Bool.false_eq_true, ↓reduceIte, hmr, Matrix.vecMul, dotProduct]
        let j₀ : Fin (rmDim (m + 1) r) := ⟨j.1, by rw [rmDim_eq_self_of_le hmr]; exact j.isLt⟩
        rw [Finset.sum_eq_single j₀]
        · simp [j₀, rmGenMatrix_of_le hmr]
        · intro i _ hij
          have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
          simp [rmGenMatrix_of_le hmr, hne]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · rcases Nat.exists_eq_add_of_le (Nat.one_le_iff_ne_zero.mpr hr0) with ⟨r', hr_eq⟩
        rw [add_comm 1 r'] at hr_eq
        subst hr_eq
        have hlt_m : r' < m := by omega
        have hrbeq : (r' + 1 == 0) = false := beq_eq_false_iff_ne.mpr (Nat.succ_ne_zero r')
        have hhalf : (1 <<< m) = 2 ^ m := Nat.one_shiftLeft m
        have hdim_succ : rmDim (m + 1) (r' + 1) = rmDim m (r' + 1) + rmDim m r' :=
          rmDim_succ_succ m r'
        have hdim_nat : rmDimNat m (r' + 1) = rmDim m (r' + 1) := rmDimNat_eq m (r' + 1)
        let u : Fin (rmDim (m + 1) (r' + 1)) → ZMod 2 :=
          fun i ↦ zmod2Bit (mask.testBit (off + i.1))
        let u₁ : Fin (rmDim m (r' + 1)) → ZMod 2 :=
          fun i ↦ zmod2Bit (mask.testBit (off + i.1))
        let u₂ : Fin (rmDim m r') → ZMod 2 :=
          fun i ↦ zmod2Bit (mask.testBit (off + rmDim m (r' + 1) + i.1))
        have ih1 := rmEvalBit_eq_vecMul m (r' + 1) mask off
        have ih2 := rmEvalBit_eq_vecMul m r' mask (off + rmDim m (r' + 1))
        have hsplit : (u ᵥ* rmGenMatrix (m + 1) (r' + 1)) j =
            (∑ i : Fin (rmDim m (r' + 1)),
              u₁ i * rmGenMatrix (m + 1) (r' + 1)
                ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ j) +
            (∑ i : Fin (rmDim m r'),
              u₂ i * rmGenMatrix (m + 1) (r' + 1)
                ⟨rmDim m (r' + 1) + i.1, by have := i.isLt; omega⟩ j) := by
          simp only [Matrix.vecMul, dotProduct]
          have heq := Equiv.sum_comp (localRowSplitEquiv m r')
            (fun i ↦ u i * rmGenMatrix (m + 1) (r' + 1) i j)
          rw [← heq, Fintype.sum_sum_type]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ rfl)
            (Finset.sum_congr rfl fun i _ ↦ ?_)
          have hrow : (localRowSplitEquiv m r') (Sum.inr i) =
              ⟨rmDim m (r' + 1) + i.1, by have := i.isLt; omega⟩ :=
            Fin.ext (by simp [localRowSplitEquiv])
          rw [hrow]
          dsimp only [u, u₂]
          rw [Nat.add_assoc]
        simp only [rmEvalBit, hrbeq, Bool.false_eq_true, ↓reduceIte, hmr, hhalf, Nat.add_sub_cancel,
          hdim_nat]
        split_ifs with hj
        · let j' : Fin (2 ^ m) := ⟨j.1, hj⟩
          rw [ih1 j', hsplit]
          have htop : (∑ i : Fin (rmDim m (r' + 1)),
              u₁ i * rmGenMatrix (m + 1) (r' + 1)
                ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ j) =
              (u₁ ᵥ* rmGenMatrix m (r' + 1)) j' := by
            simp only [Matrix.vecMul, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← rmGenMatrix_succ_succ_top_left hlt_m i j']
          have hbot : (∑ i : Fin (rmDim m r'),
              u₂ i * rmGenMatrix (m + 1) (r' + 1)
                ⟨rmDim m (r' + 1) + i.1, by have := i.isLt; omega⟩ j) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              have h0 := rmGenMatrix_succ_succ_bot_left hlt_m i j'
              rw [h0, mul_zero]
          rw [htop, hbot, add_zero]
        · have hj'lt : j.1 < 2 ^ m * 2 := by simpa [pow_succ] using j.isLt
          let j' : Fin (2 ^ m) := ⟨j.1 - 2 ^ m, by omega⟩
          rw [zmod2Bit_xor, ih1 j', ih2 j', hsplit]
          have htop : (∑ i : Fin (rmDim m (r' + 1)),
              u₁ i * rmGenMatrix (m + 1) (r' + 1)
                ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ j) =
              (u₁ ᵥ* rmGenMatrix m (r' + 1)) j' := by
            simp only [Matrix.vecMul, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmat : rmGenMatrix (m + 1) (r' + 1)
                ⟨i.1, Nat.lt_of_lt_of_le i.isLt (by omega)⟩ j =
                rmGenMatrix m (r' + 1) i j' := by
              rw [← rmGenMatrix_succ_succ_top_right hlt_m i j']
              congr 1
              exact Fin.ext (by dsimp [j']; omega)
            rw [hmat]
          have hbot : (∑ i : Fin (rmDim m r'),
              u₂ i * rmGenMatrix (m + 1) (r' + 1)
                ⟨rmDim m (r' + 1) + i.1, by have := i.isLt; omega⟩ j) =
              (u₂ ᵥ* rmGenMatrix m r') j' := by
            simp only [Matrix.vecMul, dotProduct]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hmat : rmGenMatrix (m + 1) (r' + 1)
                ⟨rmDim m (r' + 1) + i.1, by have := i.isLt; omega⟩ j =
                rmGenMatrix m r' i j' := by
              rw [← rmGenMatrix_succ_succ_bot_right hlt_m i j']
              congr 1
              exact Fin.ext (by dsimp [j']; omega)
            rw [hmat]
          rw [htop, hbot]

private def block32Equiv (k : ℕ) : (Fin (2 ^ k) × Fin 32) ≃ Fin (2 ^ (k + 5)) where
  toFun p := ⟨p.1.1 * 32 + p.2.1, by
    have hpow : 2 ^ (k + 5) = 2 ^ k * 32 := by rw [pow_add]; norm_num
    have hl := p.2.isLt; have hb := p.1.isLt; omega⟩
  invFun j :=
    (⟨j.1 / 32, by
      have hj : j.1 < 2 ^ k * 32 := by simpa [pow_add] using j.isLt
      omega⟩,
     ⟨j.1 % 32, Nat.mod_lt _ (by norm_num)⟩)
  left_inv p := by
    ext
    · dsimp; have hl := p.2.isLt; omega
    · dsimp; have hl := p.2.isLt; omega
  right_inv j := by
    ext; dsimp; omega

/-- Block-wise `BitVec 32` Plotkin encoder for `RM(k + 5, r)`, packing consecutive blocks of
`32` output coordinates into `2 ^ k` words of type `BitVec 32`. -/
@[expose] def rmEncodeWords5 (k r : ℕ) (u : Fin (rmDim (k + 5) r) → ZMod 2)
    (b : Fin (2 ^ k)) : BitVec 32 :=
  bitVec32OfFn fun l : Fin 32 ↦
    (rmEncode (k + 5) r u ⟨b.1 * 32 + l.1, by
      have hpow : 2 ^ (k + 5) = 2 ^ k * 32 := by rw [pow_add]; norm_num
      have hl := l.isLt; have hb := b.isLt; omega⟩ == 1)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]

/-- Exact Hamming-weight identity between `rmEncode (k + 5) r u` and the packed `BitVec 32`
Plotkin encoder `rmEncodeWords5 k r u`. -/
theorem hammingNorm_rmEncode_add_five (k r : ℕ) (u : Fin (rmDim (k + 5) r) → ZMod 2) :
    hammingNorm (rmEncode (k + 5) r u) = ∑ b : Fin (2 ^ k), pop32 (rmEncodeWords5 k r u b) := by
  rw [hammingNorm, Finset.card_filter,
    ← Equiv.sum_comp (block32Equiv k)
      (fun j ↦ if rmEncode (k + 5) r u j ≠ 0 then 1 else 0),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pop32]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hlt : b.1 * 32 + l.1 < 2 ^ (k + 5) := by
    have hpow : 2 ^ (k + 5) = 2 ^ k * 32 := by rw [pow_add]; norm_num
    have hl := l.isLt; have hb := b.isLt; omega
  simp only [rmEncodeWords5, bitVec32OfFn_getLsbD, block32Equiv, Equiv.coe_fn_mk]
  rcases zmod2_cases (rmEncode (k + 5) r u ⟨b.1 * 32 + l.1, hlt⟩) with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Binary message vector `u ∈ 𝔽_2^{rmDim 10 r}` whose `1`-indexed support is `supp`
(`app-codewords.tex:59-71`). -/
@[expose] def supportMsg10 (r : ℕ) (supp : Finset ℕ) : Fin (rmDim 10 r) → ZMod 2 :=
  fun i ↦ if i.1 + 1 ∈ supp then 1 else 0

/-- Encoding `supportMsg10 r supp` via `rmEncode 10 r` coincides with multiplying on the left by
the recursive generator matrix `rmGenMatrix 10 r` (`app-codewords.tex:23-31`). -/
theorem supportMsg10_vecMul_rmGenMatrix_eq (r : ℕ) (supp : Finset ℕ) :
    supportMsg10 r supp ᵥ* rmGenMatrix 10 r = rmEncode 10 r (supportMsg10 r supp) :=
  vecMul_rmGenMatrix_eq_rmEncode 10 r (supportMsg10 r supp)

private def listContains4 (l1 l2 l3 l4 : List ℕ) (n : ℕ) : Bool :=
  l1.any (· == n) || l2.any (· == n) || l3.any (· == n) || l4.any (· == n)

private lemma decide_mem_toFinset_eq_listContains4 (l1 l2 l3 l4 : List ℕ) (n : ℕ) :
    decide (n ∈ (l1 ++ l2 ++ l3 ++ l4).toFinset) = listContains4 l1 l2 l3 l4 n := by
  apply Bool.eq_iff_iff.mpr
  simp [listContains4, List.mem_toFinset, Bool.or_eq_true, or_assoc]

private def tab3_328_l1 : List ℕ :=
  [1, 9, 11, 14, 15, 18, 20, 23, 24, 25, 27, 31, 34, 35, 36, 43, 47, 48, 49, 50, 54, 59]

private def tab3_328_l2 : List ℕ :=
  [61, 62, 65, 67, 69, 71, 72, 73, 79, 82, 83, 84, 86, 87, 91, 94, 95, 98, 99, 100, 102, 107]

private def tab3_328_l3 : List ℕ :=
  [108, 110, 111, 112, 113, 116, 117, 118, 120, 121, 122, 123, 124, 126, 129, 130, 131, 132,
   135, 136, 137, 138]

private def tab3_328_l4 : List ℕ :=
  [140, 141, 143, 144, 145, 146, 147, 148, 149, 150, 151, 153, 154, 155, 159, 160, 163, 164,
   166, 172, 173, 176]

/-- `1`-indexed message-vector support for weight `328` in `RM(10, 3)` (`tab:rmsp10_3`,
`app-codewords.tex:6-18`). -/
def tab3_328_supp : Finset ℕ := (tab3_328_l1 ++ tab3_328_l2 ++ tab3_328_l3 ++ tab3_328_l4).toFinset

private def tab3_328_mask : ℕ := 0x982cc77fdbcf2fb9ec2e646e41d53423c40e45ca6501

private def tab3_480_l1 : List ℕ :=
  [7, 12, 13, 14, 15, 17, 19, 20, 22, 27, 28, 29, 30, 31, 32, 35, 36, 38, 39, 41, 42, 48]

private def tab3_480_l2 : List ℕ :=
  [50, 54, 55, 56, 57, 60, 67, 68, 70, 72, 73, 75, 76, 80, 82, 83, 85, 86, 88, 91, 93, 95]

private def tab3_480_l3 : List ℕ :=
  [96, 97, 98, 99, 100, 102, 103, 104, 107, 109, 111, 116, 118, 119, 121, 123, 124, 126, 128,
   129, 130, 131]

private def tab3_480_l4 : List ℕ :=
  [133, 139, 142, 143, 144, 148, 150, 151, 156, 162, 164, 165, 166, 167, 168, 169, 170, 171,
   173, 174, 175, 176]

/-- `1`-indexed message-vector support for weight `480` in `RM(10, 3)` (`tab:rmsp10_3`,
`app-codewords.tex:6-18`). -/
def tab3_480_supp : Finset ℕ := (tab3_480_l1 ++ tab3_480_l2 ++ tab3_480_l3 ++ tab3_480_l4).toFinset

private def tab3_480_mask : ℕ := 0xf7fa0868e417ad6854efd4b68dac09e2836cfc2d7840

private def tab3_512_l1 : List ℕ :=
  [1, 3, 6, 8, 12, 14, 15, 16, 18, 19, 20, 25, 27, 30, 32, 35, 36, 37, 38, 40, 41, 42, 43, 44,
   47]

private def tab3_512_l2 : List ℕ :=
  [48, 50, 51, 52, 54, 55, 56, 59, 62, 63, 66, 67, 71, 72, 77, 78, 79, 82, 85, 87, 88, 89, 91,
   92, 96]

private def tab3_512_l3 : List ℕ :=
  [99, 100, 101, 102, 103, 104, 105, 106, 108, 110, 113, 114, 115, 116, 120, 121, 123, 125, 126,
   127, 128, 129, 130, 132, 133]

private def tab3_512_l4 : List ℕ :=
  [135, 136, 140, 141, 143, 147, 149, 150, 151, 152, 154, 155, 161, 164, 165, 167, 168, 169,
   170, 171, 172, 173, 175, 176]

/-- `1`-indexed message-vector support for weight `512` in `RM(10, 3)` (`tab:rmsp10_3`,
`app-codewords.tex:6-18`). -/
def tab3_512_supp : Finset ℕ := (tab3_512_l1 ++ tab3_512_l2 ++ tab3_512_l3 ++ tab3_512_l4).toFinset

private def tab3_512_mask : ℕ := 0xdfd906f458dbf58f2bfc8dd270c664eecfbca50ee8a5

private def tab4_164_l1 : List ℕ :=
  [2, 3, 8, 19, 22, 24, 27, 29, 30, 32, 33, 34, 39, 40, 41, 42, 44, 45, 47, 49, 51, 52, 53, 54,
   59, 61, 65, 69, 76, 77, 78, 79, 81, 84, 85, 88, 90, 91, 93, 94, 95, 99, 101, 104, 107]

private def tab4_164_l2 : List ℕ :=
  [109, 112, 113, 117, 119, 120, 123, 124, 126, 127, 131, 133, 134, 135, 136, 137, 141, 143, 144,
   145, 146, 152, 155, 159, 160, 161, 165, 171, 172, 176, 178, 184, 186, 187, 188, 190, 191, 195,
   197, 199, 201, 205, 207, 209, 211]

private def tab4_164_l3 : List ℕ :=
  [213, 214, 216, 217, 219, 222, 223, 224, 226, 230, 232, 233, 235, 236, 240, 241, 242, 243, 244,
   247, 248, 252, 253, 254, 255, 259, 261, 264, 267, 269, 273, 275, 276, 279, 281, 282, 283, 285,
   286, 288, 289, 292, 293, 294, 295]

private def tab4_164_l4 : List ℕ :=
  [296, 302, 303, 305, 307, 308, 309, 311, 312, 314, 315, 317, 319, 327, 333, 336, 338, 341, 345,
   346, 347, 349, 350, 351, 355, 361, 362, 365, 367, 372, 374, 379, 382, 383, 384, 385, 386]

/-- `1`-indexed message-vector support for weight `164` in `RM(10, 4)` (`tab:rmsp10_4`,
`app-codewords.tex:38-53`). -/
def tab4_164_supp : Finset ℕ := (tab4_164_l1 ++ tab4_164_l2 ++ tab4_164_l3 ++ tab4_164_l4).toFinset

private def tab4_164_mask : ℕ := (0x1f21429823b8948202b6eb07cdba68a4a3c67c6d172daa8aa <<< 193) |||
  0x6e828c11c483d1f46cd1949476997811143d5bc3b4a40086

private def tab4_216_l1 : List ℕ :=
  [7, 9, 10, 19, 23, 25, 26, 27, 29, 31, 32, 38, 42, 47, 49, 57, 58, 59, 64, 69, 72, 73, 74,
   77, 82, 84, 85, 88, 92, 93, 96, 98, 99, 106, 109, 110, 113, 117, 127]

private def tab4_216_l2 : List ℕ :=
  [130, 134, 135, 136, 138, 139, 143, 147, 148, 150, 154, 155, 158, 162, 165, 166, 172, 174, 176,
   179, 182, 183, 185, 187, 190, 192, 194, 202, 204, 205, 208, 209, 212, 213, 221, 223, 226, 227,
   229]

private def tab4_216_l3 : List ℕ :=
  [231, 233, 237, 238, 239, 240, 242, 243, 245, 248, 249, 258, 259, 263, 265, 267, 269, 271, 275,
   276, 278, 280, 282, 283, 285, 287, 289, 294, 295, 296, 297, 298, 299, 303, 307, 312, 313, 315,
   316]

private def tab4_216_l4 : List ℕ :=
  [317, 318, 319, 320, 322, 323, 326, 327, 333, 335, 336, 337, 338, 341, 342, 348, 349, 351, 352,
   355, 356, 358, 359, 360, 361, 367, 368, 369, 371, 373, 377, 378, 380, 382, 383, 386]

/-- `1`-indexed message-vector support for weight `216` in `RM(10, 4)` (`tab:rmsp10_4`,
`app-codewords.tex:38-53`). -/
def tab4_216_supp : Finset ℕ := (tab4_216_l1 ++ tab4_216_l2 ++ tab4_216_l3 ++ tab4_216_l4).toFinset

private def tab4_216_mask : ℕ := (0x1358ae0f66c19e8337ec223f0ab562aa300cb78ab280ccd01 <<< 193) |||
  0xa564a832262c46e240113206989a139087014220d7440340

private def tab4_512_l1 : List ℕ :=
  [4, 5, 7, 8, 9, 16, 22, 23, 25, 28, 29, 31, 32, 36, 37, 38, 39, 40, 41, 42, 43, 48, 50, 51,
   52, 54, 55, 56, 57, 59, 61, 64, 66, 67, 68, 70, 72, 73, 74, 81, 82, 83, 90, 93, 94, 103,
   104, 105, 107]

private def tab4_512_l2 : List ℕ :=
  [109, 110, 112, 113, 114, 118, 121, 124, 125, 128, 130, 131, 133, 134, 135, 136, 137, 138, 141,
   143, 144, 145, 146, 152, 153, 155, 157, 161, 163, 165, 166, 168, 169, 170, 172, 175, 177, 178,
   179, 180, 182, 183, 184, 186, 187, 188, 189, 191, 193]

private def tab4_512_l3 : List ℕ :=
  [200, 201, 202, 203, 204, 206, 207, 208, 209, 211, 213, 214, 216, 217, 218, 219, 224, 226, 230,
   231, 235, 237, 243, 245, 247, 248, 254, 255, 256, 259, 264, 266, 267, 272, 273, 282, 283, 284,
   285, 286, 290, 292, 293, 295, 297, 298, 300, 303, 306]

private def tab4_512_l4 : List ℕ :=
  [308, 312, 313, 316, 317, 318, 319, 320, 321, 323, 324, 325, 329, 331, 333, 334, 337, 341, 343,
   346, 347, 349, 350, 351, 352, 353, 355, 357, 358, 359, 360, 364, 367, 368, 370, 371, 372, 373,
   374, 375, 376, 378, 381, 382, 383, 384, 385, 386]

/-- `1`-indexed message-vector support for weight `512` in `RM(10, 4)` (`tab:rmsp10_4`,
`app-codewords.tex:38-53`). -/
def tab4_512_supp : Finset ℕ := (tab4_512_l1 ++ tab4_512_l2 ++ tab4_512_l3 ++ tab4_512_l4).toFinset

private def tab4_512_mask : ℕ := (0x1f97f647afb289a8efcc525ad1f00c342706a0a3143daf7c0 <<< 193) |||
  0x15eef4bb51583d3f69923b5c0320703ae95ee87f8d96081d8

private def rmEvalWeight10 (r mask : ℕ) : ℕ :=
  (List.finRange 32).foldl
    (fun acc a ↦ acc + (List.finRange 32).foldl
      (fun acc' b ↦ if rmEvalBit 10 r mask 0 (a.1 * 32 + b.1) then acc' + 1 else acc') 0) 0

private lemma foldl_add_fin32 (f : Fin 32 → ℕ) :
    ∀ (xs : List (Fin 32)) (acc : ℕ),
      xs.foldl (fun a x ↦ a + f x) acc = acc + (xs.map f).sum
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [foldl_add_fin32 f xs (acc + f x)]
    omega

private lemma rmEvalWeight10_eq_sum (r mask : ℕ) :
    rmEvalWeight10 r mask =
      ∑ a : Fin 32, ∑ b : Fin 32,
        if rmEvalBit 10 r mask 0 (a.1 * 32 + b.1) = true then 1 else 0 := by
  have hinner : ∀ a : Fin 32,
      (List.finRange 32).foldl
        (fun acc' (b : Fin 32) ↦
          if rmEvalBit 10 r mask 0 (a.1 * 32 + b.1) then acc' + 1 else acc') 0 =
      ∑ b : Fin 32, if rmEvalBit 10 r mask 0 (a.1 * 32 + b.1) = true then 1 else 0 := by
    intro a
    have hstep : (fun acc' (b : Fin 32) ↦
        if rmEvalBit 10 r mask 0 (a.1 * 32 + b.1) then acc' + 1 else acc') =
        fun acc' (b : Fin 32) ↦
          acc' + (if rmEvalBit 10 r mask 0 (a.1 * 32 + b.1) = true then 1 else 0) := by
      ext acc' b; split_ifs <;> omega
    rw [hstep, foldl_add_fin32, zero_add]
    rfl
  rw [rmEvalWeight10]
  simp_rw [hinner]
  rw [foldl_add_fin32, zero_add]
  rfl

private lemma hammingNorm_rmEncode_of_mask3 {supp : Finset ℕ} {l1 l2 l3 l4 : List ℕ}
    (hsupp : supp = (l1 ++ l2 ++ l3 ++ l4).toFinset) {mask ω : ℕ}
    (hc0 : ∀ k : Fin 44, mask.testBit k.1 = listContains4 l1 l2 l3 l4 (k.1 + 1))
    (hc1 : ∀ k : Fin 44, mask.testBit (44 + k.1) = listContains4 l1 l2 l3 l4 (44 + k.1 + 1))
    (hc2 : ∀ k : Fin 44, mask.testBit (88 + k.1) = listContains4 l1 l2 l3 l4 (88 + k.1 + 1))
    (hc3 : ∀ k : Fin 44, mask.testBit (132 + k.1) = listContains4 l1 l2 l3 l4 (132 + k.1 + 1))
    (hwt : rmEvalWeight10 3 mask = ω) :
    hammingNorm (rmEncode 10 3 (supportMsg10 3 supp)) = ω := by
  subst hsupp
  have hdim10_3 : rmDim 10 3 = 176 := by decide
  have hu : supportMsg10 3 (l1 ++ l2 ++ l3 ++ l4).toFinset =
      fun i : Fin (rmDim 10 3) ↦ zmod2Bit (mask.testBit (0 + i.1)) := by
    ext i
    have hi : i.1 < 176 := by have := i.isLt; omega
    have hm : mask.testBit i.1 = decide (i.1 + 1 ∈ (l1 ++ l2 ++ l3 ++ l4).toFinset) := by
      rw [decide_mem_toFinset_eq_listContains4]
      by_cases h1 : i.1 < 44
      · exact hc0 ⟨i.1, h1⟩
      · by_cases h2 : i.1 < 88
        · have h := hc1 ⟨i.1 - 44, by omega⟩
          have heq : 44 + (i.1 - 44) = i.1 := by omega
          rwa [heq] at h
        · by_cases h3 : i.1 < 132
          · have h := hc2 ⟨i.1 - 88, by omega⟩
            have heq : 88 + (i.1 - 88) = i.1 := by omega
            rwa [heq] at h
          · have h := hc3 ⟨i.1 - 132, by omega⟩
            have heq : 132 + (i.1 - 132) = i.1 := by omega
            rwa [heq] at h
    by_cases hmem : i.1 + 1 ∈ (l1 ++ l2 ++ l3 ++ l4).toFinset <;>
      simp [supportMsg10, zmod2Bit, hm]
  rw [hu, ← vecMul_rmGenMatrix_eq_rmEncode, hammingNorm, Finset.card_filter,
    ← Equiv.sum_comp (block32Equiv 5)
      (fun j ↦ if ((fun i : Fin (rmDim 10 3) ↦
        zmod2Bit (mask.testBit (0 + i.1))) ᵥ* rmGenMatrix 10 3) j ≠ 0 then 1 else 0),
    Fintype.sum_prod_type]
  have hcongr : (∑ a : Fin 32, ∑ b : Fin 32,
      if ((fun i : Fin (rmDim 10 3) ↦
        zmod2Bit (mask.testBit (0 + i.1))) ᵥ* rmGenMatrix 10 3) (block32Equiv 5 (a, b)) ≠ 0
      then 1 else 0) =
      ∑ a : Fin 32, ∑ b : Fin 32,
        if rmEvalBit 10 3 mask 0 (a.1 * 32 + b.1) = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hb := rmEvalBit_eq_vecMul 10 3 mask 0 (block32Equiv 5 (a, b))
    have hiff : ((fun i : Fin (rmDim 10 3) ↦
        zmod2Bit (mask.testBit (0 + i.1))) ᵥ* rmGenMatrix 10 3) (block32Equiv 5 (a, b)) ≠ 0 ↔
        rmEvalBit 10 3 mask 0 (a.1 * 32 + b.1) = true := by
      rw [← hb, zmod2Bit_ne_zero_iff]; rfl
    simp only [hiff]
  exact hcongr.trans ((rmEvalWeight10_eq_sum 3 mask).symm.trans hwt)

private lemma hammingNorm_rmEncode_of_mask4 {supp : Finset ℕ} {l1 l2 l3 l4 : List ℕ}
    (hsupp : supp = (l1 ++ l2 ++ l3 ++ l4).toFinset) {mask ω : ℕ}
    (hc0 : ∀ k : Fin 50, mask.testBit k.1 = listContains4 l1 l2 l3 l4 (k.1 + 1))
    (hc1 : ∀ k : Fin 50, mask.testBit (50 + k.1) = listContains4 l1 l2 l3 l4 (50 + k.1 + 1))
    (hc2 : ∀ k : Fin 50, mask.testBit (100 + k.1) = listContains4 l1 l2 l3 l4 (100 + k.1 + 1))
    (hc3 : ∀ k : Fin 50, mask.testBit (150 + k.1) = listContains4 l1 l2 l3 l4 (150 + k.1 + 1))
    (hc4 : ∀ k : Fin 50, mask.testBit (200 + k.1) = listContains4 l1 l2 l3 l4 (200 + k.1 + 1))
    (hc5 : ∀ k : Fin 50, mask.testBit (250 + k.1) = listContains4 l1 l2 l3 l4 (250 + k.1 + 1))
    (hc6 : ∀ k : Fin 50, mask.testBit (300 + k.1) = listContains4 l1 l2 l3 l4 (300 + k.1 + 1))
    (hc7 : ∀ k : Fin 36, mask.testBit (350 + k.1) = listContains4 l1 l2 l3 l4 (350 + k.1 + 1))
    (hwt : rmEvalWeight10 4 mask = ω) :
    hammingNorm (rmEncode 10 4 (supportMsg10 4 supp)) = ω := by
  subst hsupp
  have hdim10_4 : rmDim 10 4 = 386 := by decide
  have hu : supportMsg10 4 (l1 ++ l2 ++ l3 ++ l4).toFinset =
      fun i : Fin (rmDim 10 4) ↦ zmod2Bit (mask.testBit (0 + i.1)) := by
    ext i
    have hi : i.1 < 386 := by have := i.isLt; omega
    have hm : mask.testBit i.1 = decide (i.1 + 1 ∈ (l1 ++ l2 ++ l3 ++ l4).toFinset) := by
      rw [decide_mem_toFinset_eq_listContains4]
      by_cases h0 : i.1 < 50
      · exact hc0 ⟨i.1, h0⟩
      · by_cases h1 : i.1 < 100
        · have h := hc1 ⟨i.1 - 50, by omega⟩; have heq : 50 + (i.1 - 50) = i.1 := by omega
          rwa [heq] at h
        · by_cases h2 : i.1 < 150
          · have h := hc2 ⟨i.1 - 100, by omega⟩; have heq : 100 + (i.1 - 100) = i.1 := by omega
            rwa [heq] at h
          · by_cases h3 : i.1 < 200
            · have h := hc3 ⟨i.1 - 150, by omega⟩; have heq : 150 + (i.1 - 150) = i.1 := by omega
              rwa [heq] at h
            · by_cases h4 : i.1 < 250
              · have h := hc4 ⟨i.1 - 200, by omega⟩; have heq : 200 + (i.1 - 200) = i.1 := by omega
                rwa [heq] at h
              · by_cases h5 : i.1 < 300
                · have h := hc5 ⟨i.1 - 250, by omega⟩
                  have heq : 250 + (i.1 - 250) = i.1 := by omega
                  rwa [heq] at h
                · by_cases h6 : i.1 < 350
                  · have h := hc6 ⟨i.1 - 300, by omega⟩
                    have heq : 300 + (i.1 - 300) = i.1 := by omega
                    rwa [heq] at h
                  · have h := hc7 ⟨i.1 - 350, by omega⟩
                    have heq : 350 + (i.1 - 350) = i.1 := by omega
                    rwa [heq] at h
    by_cases hmem : i.1 + 1 ∈ (l1 ++ l2 ++ l3 ++ l4).toFinset <;>
      simp [supportMsg10, zmod2Bit, hm]
  rw [hu, ← vecMul_rmGenMatrix_eq_rmEncode, hammingNorm, Finset.card_filter,
    ← Equiv.sum_comp (block32Equiv 5)
      (fun j ↦ if ((fun i : Fin (rmDim 10 4) ↦
        zmod2Bit (mask.testBit (0 + i.1))) ᵥ* rmGenMatrix 10 4) j ≠ 0 then 1 else 0),
    Fintype.sum_prod_type]
  have hcongr : (∑ a : Fin 32, ∑ b : Fin 32,
      if ((fun i : Fin (rmDim 10 4) ↦
        zmod2Bit (mask.testBit (0 + i.1))) ᵥ* rmGenMatrix 10 4) (block32Equiv 5 (a, b)) ≠ 0
      then 1 else 0) =
      ∑ a : Fin 32, ∑ b : Fin 32,
        if rmEvalBit 10 4 mask 0 (a.1 * 32 + b.1) = true then 1 else 0 := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hb := rmEvalBit_eq_vecMul 10 4 mask 0 (block32Equiv 5 (a, b))
    have hiff : ((fun i : Fin (rmDim 10 4) ↦
        zmod2Bit (mask.testBit (0 + i.1))) ᵥ* rmGenMatrix 10 4) (block32Equiv 5 (a, b)) ≠ 0 ↔
        rmEvalBit 10 4 mask 0 (a.1 * 32 + b.1) = true := by
      rw [← hb, zmod2Bit_ne_zero_iff]; rfl
    simp only [hiff]
  exact hcongr.trans ((rmEvalWeight10_eq_sum 4 mask).symm.trans hwt)

/-- Exact codeword weight `328` for the `RM(10, 3)` message vector in Table III
(`tab:rmsp10_3`, `app-codewords.tex:6-12`). -/
theorem hammingNorm_rmEncode_tab3_328 :
    hammingNorm (rmEncode 10 3 (supportMsg10 3 tab3_328_supp)) = 328 :=
  hammingNorm_rmEncode_of_mask3 rfl (mask := tab3_328_mask)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact codeword weight `480` for the `RM(10, 3)` message vector in Table III
(`tab:rmsp10_3`, `app-codewords.tex:13-15`). -/
theorem hammingNorm_rmEncode_tab3_480 :
    hammingNorm (rmEncode 10 3 (supportMsg10 3 tab3_480_supp)) = 480 :=
  hammingNorm_rmEncode_of_mask3 rfl (mask := tab3_480_mask)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact codeword weight `512` for the `RM(10, 3)` message vector in Table III
(`tab:rmsp10_3`, `app-codewords.tex:16-18`). -/
theorem hammingNorm_rmEncode_tab3_512 :
    hammingNorm (rmEncode 10 3 (supportMsg10 3 tab3_512_supp)) = 512 :=
  hammingNorm_rmEncode_of_mask3 rfl (mask := tab3_512_mask)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact codeword weight `164` for the `RM(10, 4)` message vector in Table IV
(`tab:rmsp10_4`, `app-codewords.tex:38-43`). -/
theorem hammingNorm_rmEncode_tab4_164 :
    hammingNorm (rmEncode 10 4 (supportMsg10 4 tab4_164_supp)) = 164 :=
  hammingNorm_rmEncode_of_mask4 rfl (mask := tab4_164_mask)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact codeword weight `216` for the `RM(10, 4)` message vector in Table IV
(`tab:rmsp10_4`, `app-codewords.tex:44-47`). -/
theorem hammingNorm_rmEncode_tab4_216 :
    hammingNorm (rmEncode 10 4 (supportMsg10 4 tab4_216_supp)) = 216 :=
  hammingNorm_rmEncode_of_mask4 rfl (mask := tab4_216_mask)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Exact codeword weight `512` for the `RM(10, 4)` message vector in Table IV
(`tab:rmsp10_4`, `app-codewords.tex:48-53`). -/
theorem hammingNorm_rmEncode_tab4_512 :
    hammingNorm (rmEncode 10 4 (supportMsg10 4 tab4_512_supp)) = 512 :=
  hammingNorm_rmEncode_of_mask4 rfl (mask := tab4_512_mask)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

end Papers.arxiv_2403_05893
