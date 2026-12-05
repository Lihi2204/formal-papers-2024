module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tao Zhang, Gennian Ge, "New results on
   sparse representations in unions of orthonormal bases", arXiv:2401.15571v1,
   https://arxiv.org/abs/2401.15571v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrthonormalDictionary
public import Papers.arxiv_2401_15571.FiniteFieldTrace

/-!
# Trace Orthonormal Bases, Support Sets, and Gribonval–Nielsen Optimal Dictionaries

This module formalizes Section 3 and the main sparse-representation dictionary construction of
`arXiv:2401.15571v1` (*New results on sparse representations in unions of orthonormal bases* by
Tao Zhang and Gennian Ge). For positive integers $t, r$, $q = 2^r$, $m = t r$, and $n = 2 m$,
the union $D$ of the standard basis $B_{q+1}$ and $q$ trace-character orthonormal bases
$B_a = \{B_{a,b} : b \in \mathbb{F}_{2^n}\}$ ($a \in \mathbb{F}_{2^r}$) in $\mathbb{R}^{2^n}$ has
mutual coherence $\mu(D) = 1 / q^t$ and exact spark $\eta(D) = q^t + q^{t-1}$, attaining the
Gribonval–Nielsen bound $\eta(D) \ge (1 + 1/q) / \mu(D)$.

## Main declarations

* `Papers.arxiv_2401_15571.gf2Sign_add_eq_neg_one_pow_add_gf2Bit`,
  `Papers.arxiv_2401_15571.add_one_le_of_mem_binarySubfield_of_not_mem`: `{0, 1}`-lift sign bridge
  and non-truncation bound `r + 1 ≤ m` off `binarySubfield d r`.
* `card_filter_binarySubfieldFinset_relTraceSum_one_mul_and_relTraceSum_eq_zero`,
  `Papers.arxiv_2401_15571.card_filter_relTraceSum_one_mul_and_relTraceSum_eq_zero`,
  `Papers.arxiv_2401_15571.traceNormSupportSet`,
  `Papers.arxiv_2401_15571.traceNormSupportSet_eq_filter`,
  `Papers.arxiv_2401_15571.card_traceNormSupportSet`,
  `Papers.arxiv_2401_15571.card_traceNormSupportSet_mul`: joint trace-kernel counts, support set
  $S$, subfield reduction, and $|S| = 2^{m - r} = q^{t - 1}$.
* `Papers.arxiv_2401_15571.traceBasisVec`, `Papers.arxiv_2401_15571.orthonormal_traceBasisVec`,
  `Papers.arxiv_2401_15571.traceOrthonormalBasis`,
  `Papers.arxiv_2401_15571.inner_traceBasisVec_eq_or_neg`,
  `Papers.arxiv_2401_15571.abs_inner_traceBasisVec_of_mem_binarySubfield`,
  `Papers.arxiv_2401_15571.abs_inner_traceBasisVec`,
  `Papers.arxiv_2401_15571.abs_inner_traceBasisVec_basisFun`,
  `Papers.arxiv_2401_15571.traceBasisVec_double_sum_sub_basisFun_sum_eq_zero`: trace orthonormal
  bases, cross-basis inner products, and explicit linear dependency.
* `Papers.arxiv_2401_15571.zhangGeBasisFamily`, `Papers.arxiv_2401_15571.zhangGeDict`,
  `Papers.arxiv_2401_15571.zhangGeFinDict`, `Papers.arxiv_2401_15571.mutualCoherence_zhangGeDict`,
  `Papers.arxiv_2401_15571.spark_zhangGeDict`,
  `Papers.arxiv_2401_15571.mutualCoherence_zhangGeFinDict`,
  `Papers.arxiv_2401_15571.spark_zhangGeFinDict`,
  `Papers.arxiv_2401_15571.exists_dictionary_orthonormalBasisUnion_spark_and_mutualCoherence`,
  `Papers.arxiv_2401_15571.exists_orthonormalBasisUnion_attaining_gribonval_nielsen`,
  `Papers.arxiv_2401_15571.isSparsestRepresentation_unique_zhangGeFinDict`,
  `Papers.arxiv_2401_15571.zhangGeFinDictThreeTwo`,
  `Papers.arxiv_2401_15571.isDictionary_and_spark_zhangGeFinDictThreeTwo`: constructed dictionaries,
  exact spark and coherence, main theorems, sparse-recovery uniqueness, and `t = 3, r = 2` (`q = 4`)
  witness.

## Source correspondence

* `main.tex`, Section 1 (`\label{problem}`, `\label{thm1}`):
  `Papers.arxiv_2401_15571.exists_orthonormalBasisUnion_attaining_gribonval_nielsen`,
  `Papers.arxiv_2401_15571.spark_toNat_zhangGeDict_eq_gribonval_nielsen`,
  `Papers.arxiv_2401_15571.spark_toNat_zhangGeFinDict_eq_gribonval_nielsen`,
  `Papers.arxiv_2401_15571.exists_dictionary_orthonormalBasisUnion_spark_and_mutualCoherence`,
  `Papers.arxiv_2401_15571.zhangGeDict`, `Papers.arxiv_2401_15571.zhangGeFinDict`,
  `Papers.arxiv_2401_15571.spark_zhangGeFinDict`,
  `Papers.arxiv_2401_15571.mutualCoherence_zhangGeFinDict`.
* `main.tex`, Section 3 (`\label{proof}`, lines 129–260):
  * `\label{lemma4}` (lines 130–146): `Papers.arxiv_2401_15571.traceBasisVec`,
    `Papers.arxiv_2401_15571.orthonormal_traceBasisVec`,
    `Papers.arxiv_2401_15571.orthonormal_traceBasisVec_of_mem_subfield`,
    `Papers.arxiv_2401_15571.traceOrthonormalBasis`.
  * `\label{lemma5}` (lines 152–177): `Papers.arxiv_2401_15571.inner_traceBasisVec_eq_or_neg`,
    `Papers.arxiv_2401_15571.abs_inner_traceBasisVec_of_mem_binarySubfield`,
    `Papers.arxiv_2401_15571.abs_inner_traceBasisVec`.
  * `\label{lemma8}` (lines 180–186): `Papers.arxiv_2401_15571.inner_traceBasisVec_basisFun`,
    `Papers.arxiv_2401_15571.abs_inner_traceBasisVec_basisFun`.
  * `\label{lemma2}` (lines 189–205):
    `card_filter_binarySubfieldFinset_relTraceSum_one_mul_and_relTraceSum_eq_zero`,
    `Papers.arxiv_2401_15571.card_filter_relTraceSum_one_mul_and_relTraceSum_eq_zero`.
  * Support set $S$ (line 208) and `\label{lemma7}` (lines 241–250):
    `Papers.arxiv_2401_15571.traceNormSupportSet`,
    `Papers.arxiv_2401_15571.traceNormSupportSet_eq_filter`,
    `Papers.arxiv_2401_15571.card_traceNormSupportSet`,
    `Papers.arxiv_2401_15571.card_traceNormSupportSet_mul`.
  * `\label{lemma6}` (lines 210–239):
    `Papers.arxiv_2401_15571.traceBasisVec_double_sum_sub_basisFun_sum_eq_zero`,
    `Papers.arxiv_2401_15571.traceBasisVec_double_sum_sub_basisFun_sum_eq_zero_mul`.
-/

public section

open scoped InnerProductSpace Matrix Papers.arxiv_2401_15571

namespace Papers.arxiv_2401_15571

/-! ### 1. Subfield Character Counting and the Trace-Norm Support Set -/

/-- Canonical `Fintype` structure on `↥(binarySubfield n k)`. -/
noncomputable scoped instance instFintypeBinarySubfield (n k : ℕ) :
    Fintype ↥(binarySubfield n k) :=
  Fintype.ofFinite ↥(binarySubfield n k)

/-- Classical decidable membership in `binarySubfield n k`. -/
noncomputable scoped instance instDecidablePredBinarySubfield (n k : ℕ) :
    DecidablePred (· ∈ binarySubfield n k) := Classical.decPred (· ∈ binarySubfield n k)

/-- On `binarySubfield n 1`, `gf2Sign (x + y)` equals `(-1) ^ (gf2Bit x + gf2Bit y)`. -/
theorem gf2Sign_add_eq_neg_one_pow_add_gf2Bit {n : ℕ} {x y : GaloisField 2 n}
    (hx : x ∈ binarySubfield n 1) (hy : y ∈ binarySubfield n 1) :
    gf2Sign (x + y) = (-1 : ℝ) ^ (gf2Bit x + gf2Bit y) := by
  rw [gf2Sign_add_of_mem hx hy, gf2Sign_eq_neg_one_pow_gf2Bit, gf2Sign_eq_neg_one_pow_gf2Bit,
    pow_add]

/-- Strict tower step `r + 1 ≤ m` whenever `y ∈ binarySubfield d m` and `y ∉ binarySubfield d r`
(`0 < d`, `0 < r`, `r ∣ m`, `m ∣ d`), ensuring `m - r - 1` never truncates. -/
theorem add_one_le_of_mem_binarySubfield_of_not_mem {r m d : ℕ} (hd : 0 < d) (hr : 0 < r)
    (hrm : r ∣ m) (hmd : m ∣ d) {y : GaloisField 2 d} (hy : y ∈ binarySubfield d m)
    (hyr : y ∉ binarySubfield d r) : r + 1 ≤ m := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmd hd
  rcases hrm with ⟨t, rfl⟩
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at hm
  have ht1 : t ≠ 1 := fun h ↦ hyr (by simpa [h] using hy)
  exact Nat.succ_le_of_lt (by simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < t) hr)

private lemma sum_gf2Sign_eq_two_mul_card_filter_sub_card {α : Type*} {n : ℕ} (s : Finset α)
    (f : α → GaloisField 2 n) :
    ∑ b ∈ s, gf2Sign (f b) = 2 * ((s.filter fun b ↦ f b = 0).card : ℝ) - (s.card : ℝ) := by
  have h1 (b : α) : gf2Sign (f b) = (if f b = 0 then (2 : ℝ) else 0) - 1 := by
    linarith [one_add_gf2Sign (f b)]
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, mul_one, mul_comm _ (2 : ℝ)]

/-- Character sum over `{b ∈ binarySubfieldFinset d m | relTraceSum r m b = 0}`: equals
`2 ^ (m - r)` if `y ∈ binarySubfield d r` and `0` otherwise. -/
theorem sum_filter_relTraceSum_eq_zero_gf2Sign_relTraceSum_one_mul {r m d : ℕ} (hd : 0 < d)
    (hrm : r ∣ m) (hmd : m ∣ d) {y : GaloisField 2 d} (hy : y ∈ binarySubfield d m) :
    ∑ b ∈ (binarySubfieldFinset d m).filter (fun b ↦ relTraceSum r m b = 0),
        gf2Sign (relTraceSum 1 m (b * y)) =
      if y ∈ binarySubfield d r then (2 ^ (m - r) : ℝ) else 0 := by
  have hm : 0 < m := Nat.pos_of_dvd_of_pos hmd hd
  have hrd : r ∣ d := dvd_trans hrm hmd
  have hlhs : (2 ^ r : ℝ) *
        (∑ b ∈ (binarySubfieldFinset d m).filter (fun b ↦ relTraceSum r m b = 0),
          gf2Sign (relTraceSum 1 m (b * y))) =
      ∑ b ∈ binarySubfieldFinset d m, gf2Sign (relTraceSum 1 m (b * y)) *
        ∑ α ∈ binarySubfieldFinset d r, gf2Sign (relTraceSum 1 r (α * relTraceSum r m b)) := by
    have hterm (b : GaloisField 2 d) (hb : b ∈ binarySubfieldFinset d m) :
        gf2Sign (relTraceSum 1 m (b * y)) *
            (∑ α ∈ binarySubfieldFinset d r, gf2Sign (relTraceSum 1 r (α * relTraceSum r m b))) =
          if relTraceSum r m b = 0 then (2 ^ r : ℝ) * gf2Sign (relTraceSum 1 m (b * y)) else 0 := by
      have hα : ∑ α ∈ binarySubfieldFinset d r, gf2Sign (relTraceSum 1 r (α * relTraceSum r m b)) =
          if relTraceSum r m b = 0 then (2 ^ r : ℝ) else 0 := by
        simpa only [mul_comm _ (relTraceSum r m b)] using
          sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul hd hrd
            (relTraceSum_mem_binarySubfield_of_mem hrm (mem_binarySubfieldFinset.mp hb))
      rw [hα]; split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  have hrhs : (∑ b ∈ binarySubfieldFinset d m, gf2Sign (relTraceSum 1 m (b * y)) *
        ∑ α ∈ binarySubfieldFinset d r, gf2Sign (relTraceSum 1 r (α * relTraceSum r m b))) =
      if y ∈ binarySubfield d r then (2 ^ m : ℝ) else 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hin (α : GaloisField 2 d) (hα : α ∈ binarySubfieldFinset d r) :
        ∑ b ∈ binarySubfieldFinset d m, gf2Sign (relTraceSum 1 m (b * y)) *
            gf2Sign (relTraceSum 1 r (α * relTraceSum r m b)) =
          if α = y then (2 ^ m : ℝ) else 0 := by
      have hα_r := mem_binarySubfieldFinset.mp hα
      have hα_m := mem_binarySubfield_of_dvd hrm hα_r
      have hterm (b : GaloisField 2 d) (hb : b ∈ binarySubfieldFinset d m) :
          gf2Sign (relTraceSum 1 m (b * y)) * gf2Sign (relTraceSum 1 r (α * relTraceSum r m b)) =
            gf2Sign (relTraceSum 1 m ((α + y) * b)) := by
        have hb_m := mem_binarySubfieldFinset.mp hb
        rw [← relTraceSum_mul_of_mem hα_r b, ← relTraceSum_trans (one_dvd r) hrm (α * b),
          ← gf2Sign_add_of_mem
            (relTraceSum_one_mem_binarySubfield_of_mem (Subfield.mul_mem _ hb_m hy))
            (relTraceSum_one_mem_binarySubfield_of_mem (Subfield.mul_mem _ hα_m hb_m)),
          ← relTraceSum_add, show b * y + α * b = (α + y) * b by ring]
      rw [Finset.sum_congr rfl hterm]
      simpa only [CharTwo.add_eq_zero] using
        sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul hd hmd (Subfield.add_mem _ hα_m hy)
    rw [Finset.sum_congr rfl hin, Finset.sum_ite_eq' (binarySubfieldFinset d r) y]
    simp only [mem_binarySubfieldFinset]
  refine mul_left_cancel₀ (by positivity : (2 ^ r : ℝ) ≠ 0) ((hlhs.trans hrhs).trans ?_)
  by_cases hyr : y ∈ binarySubfield d r <;> simp only [hyr, ↓reduceIte, mul_zero]
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_dvd hm hrm)]

/-- Joint trace-kernel cardinality inside `binarySubfieldFinset d m`: `2 ^ (m - r)` if
`y ∈ binarySubfield d r`, else `2 ^ (m - r - 1)`. -/
theorem card_filter_binarySubfieldFinset_relTraceSum_one_mul_and_relTraceSum_eq_zero
    {r m d : ℕ} (hd : 0 < d) (hr : 0 < r) (hrm : r ∣ m) (hmd : m ∣ d)
    {y : GaloisField 2 d} (hy : y ∈ binarySubfield d m) :
    ((binarySubfieldFinset d m).filter fun b ↦
        relTraceSum 1 m (b * y) = 0 ∧ relTraceSum r m b = 0).card =
      if y ∈ binarySubfield d r then 2 ^ (m - r) else 2 ^ (m - r - 1) := by
  set Bker := (binarySubfieldFinset d m).filter fun b ↦ relTraceSum r m b = 0
  set T := (binarySubfieldFinset d m).filter fun b ↦
    relTraceSum 1 m (b * y) = 0 ∧ relTraceSum r m b = 0
  have hT_eq : Bker.filter (fun b ↦ relTraceSum 1 m (b * y) = 0) = T := by
    ext b; simp only [Bker, T, Finset.mem_filter]; tauto
  have hsum := sum_filter_relTraceSum_eq_zero_gf2Sign_relTraceSum_one_mul hd hrm hmd hy
  rw [sum_gf2Sign_eq_two_mul_card_filter_sub_card, hT_eq,
    card_filter_binarySubfieldFinset_relTraceSum_eq hd hrm hmd (Subfield.zero_mem _)] at hsum
  by_cases hyr : y ∈ binarySubfield d r
  · simp only [hyr, ↓reduceIte] at hsum ⊢
    exact_mod_cast (by push_cast at hsum ⊢; linarith : (T.card : ℝ) = ((2 ^ (m - r) : ℕ) : ℝ))
  · simp only [hyr, ↓reduceIte] at hsum ⊢
    have hr1_le := add_one_le_of_mem_binarySubfield_of_not_mem hd hr hrm hmd hy hyr
    have hpow : 2 * ((2 ^ (m - r - 1) : ℕ) : ℝ) = ((2 ^ (m - r) : ℕ) : ℝ) := by
      push_cast; rw [← pow_succ', show m - r - 1 + 1 = m - r by omega]
    exact_mod_cast (by linarith : (T.card : ℝ) = ((2 ^ (m - r - 1) : ℕ) : ℝ))

/-- Ambient `GaloisField 2 m` form of the joint trace-kernel cardinality formula. -/
theorem card_filter_relTraceSum_one_mul_and_relTraceSum_eq_zero {r m : ℕ} (hr : 0 < r)
    (hrm : r ∣ m) (hm : 0 < m) (y : GaloisField 2 m) :
    (Finset.univ.filter fun b : GaloisField 2 m ↦
        relTraceSum 1 m (b * y) = 0 ∧ relTraceSum r m b = 0).card =
      if y ∈ binarySubfield m r then 2 ^ (m - r) else 2 ^ (m - r - 1) := by
  simpa only [binarySubfieldFinset_self hm] using
    card_filter_binarySubfieldFinset_relTraceSum_one_mul_and_relTraceSum_eq_zero hm hr hrm dvd_rfl
      (by rw [binarySubfield_self hm]; trivial)

/-- Support set $S = \{x \in \mathbb{F}_{2^{2m}} : \mathrm{Tr}_r^m(x^{2^m + 1}) = 0 \land
x + x^{2^m} \in \mathbb{F}_{2^r}\}$. -/
noncomputable def traceNormSupportSet (m r : ℕ) : Finset (GaloisField 2 (2 * m)) :=
  Finset.univ.filter fun x ↦
    relTraceSum r m (x ^ (2 ^ m + 1)) = 0 ∧ x + x ^ (2 ^ m) ∈ binarySubfield (2 * m) r

theorem traceNormSupportSet_def (m r : ℕ) :
    traceNormSupportSet m r = Finset.univ.filter fun x ↦
      relTraceSum r m (x ^ (2 ^ m + 1)) = 0 ∧ x + x ^ (2 ^ m) ∈ binarySubfield (2 * m) r := by rfl

@[simp, grind =]
theorem mem_traceNormSupportSet {m r : ℕ} {x : GaloisField 2 (2 * m)} :
    x ∈ traceNormSupportSet m r ↔
      relTraceSum r m (x ^ (2 ^ m + 1)) = 0 ∧ x + x ^ (2 ^ m) ∈ binarySubfield (2 * m) r := by
  simp [traceNormSupportSet_def]

/-- For `0 < r`, `r ∣ m`, and `0 < m`, `traceNormSupportSet m r` reduces to
`{x ∈ binarySubfieldFinset (2 * m) m | relTraceSum r m x = 0}`. -/
theorem traceNormSupportSet_eq_filter {m r : ℕ} (hr : 0 < r) (hrm : r ∣ m) (hm : 0 < m) :
    traceNormSupportSet m r =
      (binarySubfieldFinset (2 * m) m).filter fun x ↦ relTraceSum r m x = 0 := by
  have h2m : 0 < 2 * m := Nat.mul_pos zero_lt_two (lt_of_lt_of_le hr (Nat.le_of_dvd hm hrm))
  ext x; rw [mem_traceNormSupportSet, Finset.mem_filter, mem_binarySubfieldFinset]
  refine ⟨fun ⟨htrA, hBr⟩ ↦ ?_, fun ⟨hxm, htrx⟩ ↦ ?_⟩
  · have hx_mem : x ∈ binarySubfield (2 * m) m := by
      by_contra hx_not
      set A := x ^ (2 ^ m + 1); set B := x + gf2Conj m x
      have hB_r : B ∈ binarySubfield (2 * m) r := by simpa only [B, gf2Conj_apply] using hBr
      have hB_ne : B ≠ 0 := fun hB0 ↦ hx_not <|
        (gf2Conj_eq_self_iff_mem_binarySubfield m x).mp (CharTwo.add_eq_zero.mp hB0).symm
      have hno_root : ¬∃ z ∈ binarySubfield (2 * m) m, z ^ 2 + B * z + A = 0 := by
        rintro ⟨z, hz_m, hz_eq⟩
        have hfac : (z + x) * (z + gf2Conj m x) = z ^ 2 + B * z + A := by
          rw [show (z + x) * (z + gf2Conj m x) =
            z ^ 2 + (x + gf2Conj m x) * z + x * gf2Conj m x by ring, mul_gf2Conj_eq_pow m x]
        rw [← hfac, mul_eq_zero, CharTwo.add_eq_zero, CharTwo.add_eq_zero] at hz_eq
        rcases hz_eq with rfl | hzx
        · exact hx_not hz_m
        · have hx_eq : x = gf2Conj m z := by
            simpa only [gf2Conj_gf2Conj hm x] using congrArg (gf2Conj m) hzx.symm
          rw [hx_eq, gf2Conj_eq_self_of_mem_binarySubfield hz_m] at hx_not; exact hx_not hz_m
      refine mt (exists_mem_binarySubfield_sq_add_mul_add_eq_zero_iff h2m (dvd_mul_left m 2)
        (mem_binarySubfield_of_dvd hrm hB_r) (mul_gf2Conj_mem_binarySubfield m x) hB_ne).mpr
        hno_root ?_
      rw [div_eq_inv_mul, relTraceSum_trans (one_dvd r) hrm,
        relTraceSum_mul_of_mem (Subfield.inv_mem _ (Subfield.pow_mem _ hB_r 2)), htrA, mul_zero,
        relTraceSum_zero]
    exact ⟨hx_mem, by
      rwa [pow_succ', mem_binarySubfield.mp hx_mem, ← sq, relTraceSum_sq_eq_zero_iff] at htrA⟩
  · rw [pow_succ', mem_binarySubfield.mp hxm, ← sq, relTraceSum_sq_eq_zero_iff,
      CharTwo.add_self_eq_zero]; exact ⟨htrx, Subfield.zero_mem _⟩

/-- Exact cardinality `(traceNormSupportSet m r).card = 2 ^ (m - r)`. -/
theorem card_traceNormSupportSet {m r : ℕ} (hr : 0 < r) (hrm : r ∣ m) (hm : 0 < m) :
    (traceNormSupportSet m r).card = 2 ^ (m - r) :=
  traceNormSupportSet_eq_filter hr hrm hm ▸
    card_filter_binarySubfieldFinset_relTraceSum_eq (Nat.mul_pos zero_lt_two hm) hrm
      (dvd_mul_left m 2) (Subfield.zero_mem _)

private lemma mul_sub_self_eq_mul_sub_one (t r : ℕ) : t * r - r = r * (t - 1) := by
  rw [← Nat.sub_one_mul, mul_comm]

/-- Specialization of `card_traceNormSupportSet` to `m = t * r`. -/
theorem card_traceNormSupportSet_mul {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (traceNormSupportSet (t * r) r).card = (2 ^ r) ^ (t - 1) := by
  rw [card_traceNormSupportSet hr (dvd_mul_left r t) (Nat.mul_pos ht hr),
    mul_sub_self_eq_mul_sub_one, pow_mul]

/-! ### 2. Trace Basis Vectors, Inner Products, and Linear Dependency -/

/-- Normalized trace-character vector $B_{a,b} \in \mathbb{R}^{\mathbb{F}_{2^{2m}}}$. -/
noncomputable def traceBasisVec (m : ℕ) (a b : GaloisField 2 (2 * m)) :
    EuclideanSpace ℝ (GaloisField 2 (2 * m)) :=
  WithLp.toLp 2 fun x ↦ (1 / (2 ^ m : ℝ)) *
    gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1)) + relTraceSum 1 (2 * m) (b * x))

theorem traceBasisVec_def (m : ℕ) (a b : GaloisField 2 (2 * m)) :
    traceBasisVec m a b = WithLp.toLp 2 fun x ↦ (1 / (2 ^ m : ℝ)) *
      gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1)) + relTraceSum 1 (2 * m) (b * x)) := by rfl

@[simp, grind =]
theorem traceBasisVec_apply (m : ℕ) (a b x : GaloisField 2 (2 * m)) :
    traceBasisVec m a b x = (1 / (2 ^ m : ℝ)) *
      gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1)) + relTraceSum 1 (2 * m) (b * x)) := by rfl

/-- Multiplicative character factorization of `traceBasisVec m a b x`. -/
theorem traceBasisVec_apply_eq_mul_gf2Sign {m : ℕ} (hm : 0 < m) {a : GaloisField 2 (2 * m)}
    (ha : a ∈ binarySubfield (2 * m) m) (b x : GaloisField 2 (2 * m)) :
    traceBasisVec m a b x = (1 / (2 ^ m : ℝ)) *
      (gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1))) *
        gf2Sign (relTraceSum 1 (2 * m) (b * x))) := by
  rw [traceBasisVec_apply, gf2Sign_add_of_mem
    (relTraceSum_one_mem_binarySubfield_of_mem
      (Subfield.mul_mem _ ha (mul_gf2Conj_mem_binarySubfield m x)))
    (relTraceSum_one_mem_binarySubfield (Nat.mul_pos zero_lt_two hm) (b * x))]

/-- `{0, 1}` bit-exponent evaluation of `traceBasisVec m a b x` (`0 < m`,
`a ∈ binarySubfield (2 * m) m`). -/
theorem traceBasisVec_apply_eq_neg_one_pow_add_gf2Bit {m : ℕ} (hm : 0 < m)
    {a : GaloisField 2 (2 * m)} (ha : a ∈ binarySubfield (2 * m) m) (b x : GaloisField 2 (2 * m)) :
    traceBasisVec m a b x = (1 / (2 ^ m : ℝ)) *
      (-1 : ℝ) ^ (gf2Bit (relTraceSum 1 m (a * x ^ (2 ^ m + 1))) +
        gf2Bit (relTraceSum 1 (2 * m) (b * x))) := by
  rw [traceBasisVec_apply, gf2Sign_add_eq_neg_one_pow_add_gf2Bit
    (relTraceSum_one_mem_binarySubfield_of_mem
      (Subfield.mul_mem _ ha (mul_gf2Conj_mem_binarySubfield m x)))
    (relTraceSum_one_mem_binarySubfield (Nat.mul_pos zero_lt_two hm) (b * x))]

/-- Character-sum formula for `⟪traceBasisVec m a₁ b₁, traceBasisVec m a₂ b₂⟫_ℝ`. -/
theorem inner_traceBasisVec {m : ℕ} (hm : 0 < m) {a₁ a₂ : GaloisField 2 (2 * m)}
    (ha₁ : a₁ ∈ binarySubfield (2 * m) m) (ha₂ : a₂ ∈ binarySubfield (2 * m) m)
    (b₁ b₂ : GaloisField 2 (2 * m)) :
    ⟪traceBasisVec m a₁ b₁, traceBasisVec m a₂ b₂⟫_ℝ = (1 / (2 ^ (2 * m) : ℝ)) *
      ∑ x : GaloisField 2 (2 * m), gf2Sign (relTraceSum 1 m ((a₁ + a₂) * x ^ (2 ^ m + 1)) +
        relTraceSum 1 (2 * m) ((b₁ + b₂) * x)) := by
  have h2m : 0 < 2 * m := Nat.mul_pos zero_lt_two hm
  rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  set u₁ := relTraceSum 1 m (a₁ * x ^ (2 ^ m + 1)) + relTraceSum 1 (2 * m) (b₁ * x)
  set u₂ := relTraceSum 1 m (a₂ * x ^ (2 ^ m + 1)) + relTraceSum 1 (2 * m) (b₂ * x)
  have hu₁ := Subfield.add_mem _ (relTraceSum_one_mem_binarySubfield_of_mem
    (Subfield.mul_mem _ ha₁ (mul_gf2Conj_mem_binarySubfield m x)))
    (relTraceSum_one_mem_binarySubfield h2m (b₁ * x))
  have hu₂ := Subfield.add_mem _ (relTraceSum_one_mem_binarySubfield_of_mem
    (Subfield.mul_mem _ ha₂ (mul_gf2Conj_mem_binarySubfield m x)))
    (relTraceSum_one_mem_binarySubfield h2m (b₂ * x))
  have hsum_tr : u₂ + u₁ = relTraceSum 1 m ((a₁ + a₂) * x ^ (2 ^ m + 1)) +
      relTraceSum 1 (2 * m) ((b₁ + b₂) * x) := by
    dsimp only [u₁, u₂]; rw [add_add_add_comm, ← relTraceSum_add, ← relTraceSum_add,
      add_comm (a₂ * _), add_comm (b₂ * _), add_mul, add_mul]
  change (1 / (2 ^ m : ℝ)) * gf2Sign u₂ * ((1 / (2 ^ m : ℝ)) * gf2Sign u₁) = _
  rw [mul_mul_mul_comm, show (1 / (2 ^ m : ℝ)) * (1 / (2 ^ m : ℝ)) = 1 / (2 ^ (2 * m) : ℝ) by
    rw [two_mul, pow_add, one_div_mul_one_div], ← gf2Sign_add_of_mem hu₂ hu₁, hsum_tr]

/-- For `0 < m` and `a ∈ binarySubfield (2 * m) m`, `traceBasisVec m a` is orthonormal. -/
theorem orthonormal_traceBasisVec {m : ℕ} (hm : 0 < m) {a : GaloisField 2 (2 * m)}
    (ha : a ∈ binarySubfield (2 * m) m) : Orthonormal ℝ (traceBasisVec m a) :=
  orthonormal_iff_ite.mpr fun b₁ b₂ ↦ by
    rw [inner_traceBasisVec hm ha ha b₁ b₂]
    simp only [CharTwo.add_self_eq_zero, zero_mul, relTraceSum_zero, zero_add]
    rw [sum_gf2Sign_relTraceSum_one_mul (Nat.mul_pos zero_lt_two hm) (b₁ + b₂)]
    simp only [CharTwo.add_eq_zero]; by_cases hb : b₁ = b₂ <;> simp [hb]

/-- Subfield specialization of `orthonormal_traceBasisVec` at `m = t * r`. -/
theorem orthonormal_traceBasisVec_of_mem_subfield {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    {a : GaloisField 2 (2 * (t * r))} (ha : a ∈ binarySubfield (2 * (t * r)) r) :
    Orthonormal ℝ (traceBasisVec (t * r) a) :=
  orthonormal_traceBasisVec (Nat.mul_pos ht hr) (mem_binarySubfield_of_dvd (dvd_mul_left r t) ha)

/-- Orthonormal basis $B_a$ of `EuclideanSpace ℝ (GaloisField 2 (2 * m))`. -/
noncomputable def traceOrthonormalBasis {m : ℕ} (hm : 0 < m) {a : GaloisField 2 (2 * m)}
    (ha : a ∈ binarySubfield (2 * m) m) :
    OrthonormalBasis (GaloisField 2 (2 * m)) ℝ (EuclideanSpace ℝ (GaloisField 2 (2 * m))) :=
  OrthonormalBasis.mk (orthonormal_traceBasisVec hm ha)
    ((orthonormal_traceBasisVec hm ha).linearIndependent.span_eq_top_of_card_eq_finrank
      finrank_euclideanSpace.symm).ge

@[simp, grind =]
theorem traceOrthonormalBasis_apply {m : ℕ} (hm : 0 < m) {a : GaloisField 2 (2 * m)}
    (ha : a ∈ binarySubfield (2 * m) m) (b : GaloisField 2 (2 * m)) :
    traceOrthonormalBasis hm ha b = traceBasisVec m a b := by simp [traceOrthonormalBasis]

private lemma card_unitCircle_filter_add_gf2Conj_eq_zero_or_two {m : ℕ} (hm : 0 < m)
    {a' b₂ : GaloisField 2 (2 * m)} (ha' : a' ≠ 0) (hb₂ : b₂ ≠ 0) :
    ((gf2UnitCircle m).filter fun w ↦ a' + b₂ * (w + gf2Conj m w) = 0).card = 0 ∨
      ((gf2UnitCircle m).filter fun w ↦ a' + b₂ * (w + gf2Conj m w) = 0).card = 2 := by
  set S := (gf2UnitCircle m).filter fun w ↦ a' + b₂ * (w + gf2Conj m w) = 0
  by_cases hne : S.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hne; obtain ⟨hw₀U, hw₀_eq⟩ := Finset.mem_filter.mp hw₀
    have ha'_eq : a' = b₂ * (w₀ + gf2Conj m w₀) := CharTwo.add_eq_zero.mp hw₀_eq
    have hw₀_prod := mem_gf2UnitCircle_iff_mul_gf2Conj.mp hw₀U
    have hw₀_ne : w₀ ≠ gf2Conj m w₀ := fun hsame ↦
      ha' (by rw [← hsame, CharTwo.add_self_eq_zero, mul_zero] at ha'_eq; exact ha'_eq)
    have hS_eq : S = {w₀, gf2Conj m w₀} := by
      ext w; rw [Finset.mem_insert, Finset.mem_singleton]; refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩
      · obtain ⟨hwU, hw_eq⟩ := Finset.mem_filter.mp hw
        have hmul0 : b₂ * (w + w₀) * (w + gf2Conj m w₀) = 0 := calc
          b₂ * (w + w₀) * (w + gf2Conj m w₀)
            = b₂ * (w₀ + gf2Conj m w₀) * w + b₂ * (w ^ 2 + w₀ * gf2Conj m w₀) := by ring
          _ = w * (a' + b₂ * (w + gf2Conj m w)) := by
              rw [← ha'_eq, hw₀_prod, ← mem_gf2UnitCircle_iff_mul_gf2Conj.mp hwU]; ring
          _ = 0 := by rw [hw_eq, mul_zero]
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact Or.inl (CharTwo.add_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hb₂))
        · exact Or.inr (CharTwo.add_eq_zero.mp h2)
      · rcases hw with rfl | rfl
        · exact hw₀
        · refine Finset.mem_filter.mpr ⟨gf2Conj_mem_gf2UnitCircle hw₀U, ?_⟩
          rwa [gf2Conj_gf2Conj hm w₀, add_comm (gf2Conj m w₀) w₀]
    exact Or.inr (by rw [hS_eq, Finset.card_pair hw₀_ne])
  · exact Or.inl (Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne))

/-- For `0 < m`, distinct `a₁, a₂ ∈ binarySubfield (2 * m) m`, and any `b₁, b₂`, the inner product
`⟪traceBasisVec m a₁ b₁, traceBasisVec m a₂ b₂⟫_ℝ` equals `1 / 2 ^ m` or `-(1 / 2 ^ m)`. -/
theorem inner_traceBasisVec_eq_or_neg {m : ℕ} (hm : 0 < m) {a₁ a₂ : GaloisField 2 (2 * m)}
    (ha₁ : a₁ ∈ binarySubfield (2 * m) m) (ha₂ : a₂ ∈ binarySubfield (2 * m) m) (ha : a₁ ≠ a₂)
    (b₁ b₂ : GaloisField 2 (2 * m)) :
    ⟪traceBasisVec m a₁ b₁, traceBasisVec m a₂ b₂⟫_ℝ = 1 / (2 ^ m : ℝ) ∨
      ⟪traceBasisVec m a₁ b₁, traceBasisVec m a₂ b₂⟫_ℝ = -(1 / (2 ^ m : ℝ)) := by
  have h2m : 0 < 2 * m := Nat.mul_pos zero_lt_two hm
  set a := a₁ + a₂; set b := b₁ + b₂
  have ha_mem : a ∈ binarySubfield (2 * m) m := Subfield.add_mem _ ha₁ ha₂
  have ha_ne : a ≠ 0 := mt CharTwo.add_eq_zero.mp ha
  set a' := a ^ (2 ^ (m - 1))
  have ha'_mem : a' ∈ binarySubfield (2 * m) m := Subfield.pow_mem _ ha_mem _
  have ha'_sq : a' ^ 2 = a := sq_pow_two_pow_sub_one_of_mem hm ha_mem
  have ha'_ne : a' ≠ 0 := pow_ne_zero _ ha_ne
  set U := gf2UnitCircle m; set Fstar := (binarySubfieldFinset (2 * m) m).erase 0
  let c : GaloisField 2 (2 * m) → GaloisField 2 (2 * m) := fun u ↦ a' + (b * u + gf2Conj m (b * u))
  set N := (U.filter fun u ↦ c u = 0).card
  have hpolar : ∑ x : GaloisField 2 (2 * m),
      gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1)) + relTraceSum 1 (2 * m) (b * x)) =
        ((N : ℝ) - 1) * (2 ^ m : ℝ) := by
    rw [sum_nonzero_eq_sum_unitCircle_sum_subfield_nonzero hm]
    have hzero : gf2Sign (relTraceSum 1 m (a * (0 : GaloisField 2 (2 * m)) ^ (2 ^ m + 1)) +
        relTraceSum 1 (2 * m) (b * 0)) = 1 := by
      rw [zero_pow (by positivity), mul_zero, mul_zero, relTraceSum_zero, relTraceSum_zero,
        add_zero, gf2Sign_zero]
    have hinner (u : GaloisField 2 (2 * m)) (hu : u ∈ U) :
        ∑ v ∈ Fstar, gf2Sign (relTraceSum 1 m (a * (u * v) ^ (2 ^ m + 1)) +
            relTraceSum 1 (2 * m) (b * (u * v))) = (if c u = 0 then (2 ^ m : ℝ) else 0) - 1 := by
      have hu_norm := mem_gf2UnitCircle.mp hu
      have hcu_mem : c u ∈ binarySubfield (2 * m) m :=
        Subfield.add_mem _ ha'_mem (add_gf2Conj_mem_binarySubfield m (b * u))
      have hv_term (v : GaloisField 2 (2 * m)) (hv : v ∈ Fstar) :
          gf2Sign (relTraceSum 1 m (a * (u * v) ^ (2 ^ m + 1)) +
              relTraceSum 1 (2 * m) (b * (u * v))) = gf2Sign (relTraceSum 1 m (c u * v)) := by
        have hv_m := mem_binarySubfieldFinset.mp (Finset.mem_of_mem_erase hv)
        have huv : (u * v) ^ (2 ^ m + 1) = v ^ 2 := by
          rw [mul_pow, hu_norm, one_mul, pow_succ', mem_binarySubfield.mp hv_m, sq]
        rw [huv, ← ha'_sq, ← mul_pow, relTraceSum_one_sq_of_mem (Subfield.mul_mem _ ha'_mem hv_m),
          relTraceSum_one_two_mul hm, ← mul_assoc, gf2Conj_mul,
          gf2Conj_eq_self_of_mem_binarySubfield hv_m, ← add_mul, ← relTraceSum_add, ← add_mul]
      rw [Finset.sum_congr rfl hv_term,
        sum_binarySubfieldFinset_erase_zero_gf2Sign_relTraceSum_one_mul h2m (dvd_mul_left m 2)
          hcu_mem]; by_cases h0 : c u = 0 <;> simp [h0]
    rw [hzero, Finset.sum_congr rfl hinner, Finset.sum_sub_distrib, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, Finset.sum_const,
      nsmul_eq_mul, mul_one, card_gf2UnitCircle hm]; push_cast; ring
  have hN : N = 0 ∨ N = 2 := by
    by_cases hb : b = 0
    · refine Or.inl (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ ↦ ?_))
      simpa only [c, hb, zero_mul, gf2Conj_zero, add_zero] using ha'_ne
    · let p := (polarEquiv hm).symm ⟨b, hb⟩
      let u₀ : GaloisField 2 (2 * m) := p.1.1; let b₂ : GaloisField 2 (2 * m) := p.2.1
      have hu₀ : u₀ ∈ U := p.1.2; have hu₀_ne := ne_zero_of_mem_gf2UnitCircle hu₀
      have hb₂_m := mem_binarySubfieldFinset.mp (Finset.mem_of_mem_erase p.2.2)
      have hb_eq : u₀ * b₂ = b := by
        simpa only [coe_polarEquiv_apply] using
          congrArg Subtype.val ((polarEquiv hm).apply_symm_apply ⟨b, hb⟩)
      have hN_eq : N = (U.filter fun w ↦ a' + b₂ * (w + gf2Conj m w) = 0).card :=
        Finset.card_bij (fun u _ ↦ u₀ * u)
          (fun u hu ↦ by
            obtain ⟨huU, hcu⟩ := Finset.mem_filter.mp hu
            refine Finset.mem_filter.mpr ⟨mul_mem_gf2UnitCircle hu₀ huU, ?_⟩
            have hbu : b * u = b₂ * (u₀ * u) := by rw [← hb_eq]; ring
            dsimp only [c] at hcu
            rwa [hbu, gf2Conj_mul, gf2Conj_eq_self_of_mem_binarySubfield hb₂_m, ← mul_add] at hcu)
          (fun _ _ _ _ h ↦ mul_left_cancel₀ hu₀_ne h)
          (fun w hw ↦ by
            obtain ⟨hwU, hweq⟩ := Finset.mem_filter.mp hw
            refine ⟨u₀⁻¹ * w, Finset.mem_filter.mpr
              ⟨mul_mem_gf2UnitCircle (inv_mem_gf2UnitCircle hu₀) hwU, ?_⟩,
              mul_inv_cancel_left₀ hu₀_ne w⟩
            have hbu : b * (u₀⁻¹ * w) = b₂ * w := by
              rw [← hb_eq, mul_right_comm, mul_inv_cancel_left₀ hu₀_ne, mul_comm w b₂]
            dsimp only [c]
            rwa [hbu, gf2Conj_mul, gf2Conj_eq_self_of_mem_binarySubfield hb₂_m, ← mul_add])
      rw [hN_eq]; exact card_unitCircle_filter_add_gf2Conj_eq_zero_or_two hm ha'_ne
        (Finset.ne_of_mem_erase p.2.2)
  rw [inner_traceBasisVec hm ha₁ ha₂ b₁ b₂, hpolar,
    show (2 ^ (2 * m) : ℝ) = (2 ^ m : ℝ) * (2 ^ m : ℝ) by rw [two_mul, pow_add]]
  have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
  rcases hN with h0 | h2
  · right; rw [h0]; push_cast; field_simp; ring
  · left; rw [h2]; push_cast; field_simp; ring

/-- Cross-basis inner-product magnitude for distinct `a₁, a₂ ∈ binarySubfield (2 * m) m`. -/
theorem abs_inner_traceBasisVec_of_mem_binarySubfield {m : ℕ} (hm : 0 < m)
    {a₁ a₂ : GaloisField 2 (2 * m)} (ha₁ : a₁ ∈ binarySubfield (2 * m) m)
    (ha₂ : a₂ ∈ binarySubfield (2 * m) m) (ha : a₁ ≠ a₂) (b₁ b₂ : GaloisField 2 (2 * m)) :
    |⟪traceBasisVec m a₁ b₁, traceBasisVec m a₂ b₂⟫_ℝ| = 1 / (2 ^ m : ℝ) := by
  rcases inner_traceBasisVec_eq_or_neg hm ha₁ ha₂ ha b₁ b₂ with h | h <;>
    simp [h, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]

/-- Subfield specialization of `abs_inner_traceBasisVec_of_mem_binarySubfield`. -/
theorem abs_inner_traceBasisVec {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    {a₁ a₂ : GaloisField 2 (2 * (t * r))} (ha₁ : a₁ ∈ binarySubfield (2 * (t * r)) r)
    (ha₂ : a₂ ∈ binarySubfield (2 * (t * r)) r) (ha : a₁ ≠ a₂)
    (b₁ b₂ : GaloisField 2 (2 * (t * r))) :
    |⟪traceBasisVec (t * r) a₁ b₁, traceBasisVec (t * r) a₂ b₂⟫_ℝ| = 1 / (2 ^ (t * r) : ℝ) :=
  abs_inner_traceBasisVec_of_mem_binarySubfield (Nat.mul_pos ht hr)
    (mem_binarySubfield_of_dvd (dvd_mul_left r t) ha₁)
    (mem_binarySubfield_of_dvd (dvd_mul_left r t) ha₂) ha b₁ b₂

/-- Inner product of `traceBasisVec m a b` with the standard basis vector at `x`. -/
theorem inner_traceBasisVec_basisFun (m : ℕ) (a b x : GaloisField 2 (2 * m)) :
    ⟪traceBasisVec m a b, EuclideanSpace.basisFun (GaloisField 2 (2 * m)) ℝ x⟫_ℝ =
      traceBasisVec m a b x := by rw [real_inner_comm, EuclideanSpace.basisFun_inner]

/-- Inner-product magnitude between `traceBasisVec m a b` and any standard basis vector `e_x`. -/
theorem abs_inner_traceBasisVec_basisFun (m : ℕ) (a b x : GaloisField 2 (2 * m)) :
    |⟪traceBasisVec m a b, EuclideanSpace.basisFun (GaloisField 2 (2 * m)) ℝ x⟫_ℝ| =
      1 / (2 ^ m : ℝ) := by
  rw [inner_traceBasisVec_basisFun, traceBasisVec_apply, abs_mul, abs_gf2Sign, mul_one,
    abs_of_pos (by positivity)]

/-- Explicit linear dependency between trace basis vectors and standard basis vectors over
`traceNormSupportSet m r` (`0 < r`, `r ∣ m`, `0 < m`). -/
theorem traceBasisVec_double_sum_sub_basisFun_sum_eq_zero {m r : ℕ} (hr : 0 < r) (hrm : r ∣ m)
    (hm : 0 < m) :
    (∑ a ∈ binarySubfieldFinset (2 * m) r,
        ∑ b ∈ (binarySubfieldFinset (2 * m) m).filter (fun b ↦ relTraceSum r m b = 0),
          traceBasisVec m a b) -
      (∑ x ∈ traceNormSupportSet m r, EuclideanSpace.basisFun (GaloisField 2 (2 * m)) ℝ x) = 0 := by
  have hd : 0 < 2 * m := Nat.mul_pos zero_lt_two (lt_of_lt_of_le hr (Nat.le_of_dvd hm hrm))
  have hmd : m ∣ 2 * m := dvd_mul_left m 2
  refine sub_eq_zero.mpr ?_; ext x
  have hrhs : (∑ z ∈ traceNormSupportSet m r,
        EuclideanSpace.basisFun (GaloisField 2 (2 * m)) ℝ z) x =
      if x ∈ traceNormSupportSet m r then 1 else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, Finset.sum_ite_eq]
  have hasum : ∑ a ∈ binarySubfieldFinset (2 * m) r,
        gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1))) =
      if relTraceSum r m (x ^ (2 ^ m + 1)) = 0 then (2 ^ r : ℝ) else 0 := by
    have hterm (a : GaloisField 2 (2 * m)) (ha : a ∈ binarySubfieldFinset (2 * m) r) :
        gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1))) =
          gf2Sign (relTraceSum 1 r (relTraceSum r m (x ^ (2 ^ m + 1)) * a)) := by
      rw [relTraceSum_trans (one_dvd r) hrm,
        relTraceSum_mul_of_mem (mem_binarySubfieldFinset.mp ha), mul_comm a]
    rw [Finset.sum_congr rfl hterm]
    exact sum_binarySubfieldFinset_gf2Sign_relTraceSum_one_mul hd (dvd_trans hrm hmd)
      (relTraceSum_mem_binarySubfield_of_mem hrm (mul_gf2Conj_mem_binarySubfield m x))
  have hbsum : ∑ b ∈ (binarySubfieldFinset (2 * m) m).filter (fun b ↦ relTraceSum r m b = 0),
        gf2Sign (relTraceSum 1 (2 * m) (b * x)) =
      if x + x ^ (2 ^ m) ∈ binarySubfield (2 * m) r then (2 ^ (m - r) : ℝ) else 0 := by
    have hy_m : x + x ^ (2 ^ m) ∈ binarySubfield (2 * m) m := by
      simpa only [gf2Conj_apply] using add_gf2Conj_mem_binarySubfield m x
    have hterm (b : GaloisField 2 (2 * m))
        (hb : b ∈ (binarySubfieldFinset (2 * m) m).filter fun b ↦ relTraceSum r m b = 0) :
        gf2Sign (relTraceSum 1 (2 * m) (b * x)) =
          gf2Sign (relTraceSum 1 m (b * (x + x ^ (2 ^ m)))) := by
      rw [relTraceSum_one_two_mul hm, gf2Conj_mul, gf2Conj_eq_self_of_mem_binarySubfield
        (mem_binarySubfieldFinset.mp (Finset.mem_of_mem_filter b hb)), ← mul_add, gf2Conj_apply]
    rw [Finset.sum_congr rfl hterm]
    exact sum_filter_relTraceSum_eq_zero_gf2Sign_relTraceSum_one_mul hd hrm hmd hy_m
  have hlhs : (∑ a ∈ binarySubfieldFinset (2 * m) r,
        ∑ b ∈ (binarySubfieldFinset (2 * m) m).filter (fun b ↦ relTraceSum r m b = 0),
          traceBasisVec m a b) x =
      (1 / (2 ^ m : ℝ)) *
        (∑ a ∈ binarySubfieldFinset (2 * m) r, gf2Sign (relTraceSum 1 m (a * x ^ (2 ^ m + 1)))) *
        (∑ b ∈ (binarySubfieldFinset (2 * m) m).filter (fun b ↦ relTraceSum r m b = 0),
          gf2Sign (relTraceSum 1 (2 * m) (b * x))) := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply]
    rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by
      rw [traceBasisVec_apply_eq_mul_gf2Sign hm
        (mem_binarySubfield_of_dvd hrm (mem_binarySubfieldFinset.mp ha)) b x]
  rw [hlhs, hrhs, hasum, hbsum]; simp only [mem_traceNormSupportSet]
  by_cases h1 : relTraceSum r m (x ^ (2 ^ m + 1)) = 0 <;>
    by_cases h2 : x + x ^ (2 ^ m) ∈ binarySubfield (2 * m) r
  · simp only [h1, h2, and_self, ↓reduceIte]
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_dvd hm hrm),
      one_div_mul_cancel (by positivity)]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- Specialization of `traceBasisVec_double_sum_sub_basisFun_sum_eq_zero` to `m = t * r`. -/
theorem traceBasisVec_double_sum_sub_basisFun_sum_eq_zero_mul {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (∑ a ∈ binarySubfieldFinset (2 * (t * r)) r,
        ∑ b ∈ (binarySubfieldFinset (2 * (t * r)) (t * r)).filter
          (fun b ↦ relTraceSum r (t * r) b = 0), traceBasisVec (t * r) a b) -
      (∑ x ∈ traceNormSupportSet (t * r) r,
        EuclideanSpace.basisFun (GaloisField 2 (2 * (t * r))) ℝ x) = 0 :=
  traceBasisVec_double_sum_sub_basisFun_sum_eq_zero hr (dvd_mul_left r t) (Nat.mul_pos ht hr)

/-! ### 3. Constructed Dictionary, Spark & Mutual Coherence, and Concrete Witness -/

/-- Family of `2 ^ r + 1` orthonormal bases of `EuclideanSpace ℝ (GaloisField 2 (2 * (t * r)))`,
mapping `none` to `EuclideanSpace.basisFun` and `some a` to `traceOrthonormalBasis`. -/
noncomputable def zhangGeBasisFamily {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Option ↥(binarySubfield (2 * (t * r)) r) →
      OrthonormalBasis (GaloisField 2 (2 * (t * r))) ℝ
        (EuclideanSpace ℝ (GaloisField 2 (2 * (t * r))))
  | none => EuclideanSpace.basisFun (GaloisField 2 (2 * (t * r))) ℝ
  | some a => traceOrthonormalBasis (Nat.mul_pos ht hr)
      (mem_binarySubfield_of_dvd (dvd_mul_left r t) a.2)

theorem zhangGeBasisFamily_def {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (k : Option ↥(binarySubfield (2 * (t * r)) r)) :
    zhangGeBasisFamily ht hr k = match k with
      | none => EuclideanSpace.basisFun (GaloisField 2 (2 * (t * r))) ℝ
      | some a => traceOrthonormalBasis (Nat.mul_pos ht hr)
          (mem_binarySubfield_of_dvd (dvd_mul_left r t) a.2) := by cases k <;> rfl
@[simp, grind =] theorem zhangGeBasisFamily_none {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    zhangGeBasisFamily ht hr none =
      EuclideanSpace.basisFun (GaloisField 2 (2 * (t * r))) ℝ := by rfl
@[simp, grind =] theorem zhangGeBasisFamily_some {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (a : ↥(binarySubfield (2 * (t * r)) r)) :
    zhangGeBasisFamily ht hr (some a) = traceOrthonormalBasis (Nat.mul_pos ht hr)
      (mem_binarySubfield_of_dvd (dvd_mul_left r t) a.2) := by rfl

/-- The `(2 ^ r + 1)`-basis dictionary on `GaloisField 2 (2 * (t * r))`. -/
noncomputable def zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Matrix (GaloisField 2 (2 * (t * r)))
      (Option ↥(binarySubfield (2 * (t * r)) r) × GaloisField 2 (2 * (t * r))) ℝ :=
  Matrix.orthonormalBasisUnion (zhangGeBasisFamily ht hr)

theorem zhangGeDict_def {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    zhangGeDict ht hr = Matrix.orthonormalBasisUnion (zhangGeBasisFamily ht hr) := by rfl
@[simp, grind =] theorem colEuclidean_zhangGeDict_none {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (x : GaloisField 2 (2 * (t * r))) :
    (zhangGeDict ht hr).colEuclidean (none, x) =
      EuclideanSpace.basisFun (GaloisField 2 (2 * (t * r))) ℝ x := by simp [zhangGeDict_def]
@[simp, grind =] theorem colEuclidean_zhangGeDict_some {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (a : ↥(binarySubfield (2 * (t * r)) r)) (b : GaloisField 2 (2 * (t * r))) :
    (zhangGeDict ht hr).colEuclidean (some a, b) = traceBasisVec (t * r) a.1 b := by
  simp [zhangGeDict_def]

private lemma card_option_binarySubfield {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Fintype.card (Option ↥(binarySubfield (2 * (t * r)) r)) = 2 ^ r + 1 := by
  rw [Fintype.card_option, Fintype.card_eq_nat_card,
    natCard_binarySubfield (Nat.mul_pos zero_lt_two (Nat.mul_pos ht hr))
      (dvd_trans (dvd_mul_left r t) (dvd_mul_left (t * r) 2))]

/-- `zhangGeDict ht hr` is a union of `2 ^ r + 1` orthonormal bases. -/
theorem isOrthonormalBasisUnion_zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeDict ht hr).IsOrthonormalBasisUnion (2 ^ r + 1) :=
  zhangGeDict_def ht hr ▸
    Matrix.isOrthonormalBasisUnion_orthonormalBasisUnion (card_option_binarySubfield ht hr) _

/-- `zhangGeDict ht hr` is a unit-column dictionary. -/
theorem isDictionary_zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeDict ht hr).IsDictionary :=
  (isOrthonormalBasisUnion_zhangGeDict ht hr).isDictionary (Nat.le_add_left 1 (2 ^ r))

/-- The mutual coherence of `zhangGeDict ht hr` is `1 / (2 ^ r) ^ t`. -/
theorem mutualCoherence_zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeDict ht hr).mutualCoherence = 1 / ((2 ^ r : ℝ) ^ t) := by
  have hpow : (2 ^ (t * r) : ℝ) = (2 ^ r : ℝ) ^ t := by rw [← pow_mul, mul_comm r t]
  refine Matrix.mutualCoherence_eq_of_norm_eq_one
    (isDictionary_zhangGeDict ht hr).norm_colEuclidean (by positivity) ?_ ?_
  · rintro ⟨_ | a₁, j₁⟩ ⟨_ | a₂, j₂⟩ hp
    · rw [colEuclidean_zhangGeDict_none, colEuclidean_zhangGeDict_none,
        (EuclideanSpace.basisFun (GaloisField 2 (2 * (t * r))) ℝ).inner_eq_ite]
      simp [show j₁ ≠ j₂ from fun h ↦ hp (congrArg (Prod.mk none) h)]
    · rw [colEuclidean_zhangGeDict_none, colEuclidean_zhangGeDict_some, real_inner_comm,
        abs_inner_traceBasisVec_basisFun, hpow]
    · rw [colEuclidean_zhangGeDict_some, colEuclidean_zhangGeDict_none,
        abs_inner_traceBasisVec_basisFun, hpow]
    · by_cases ha : a₁ = a₂
      · subst ha
        have ha_m := mem_binarySubfield_of_dvd (dvd_mul_left r t) a₁.2
        rw [colEuclidean_zhangGeDict_some, colEuclidean_zhangGeDict_some,
          ← traceOrthonormalBasis_apply (Nat.mul_pos ht hr) ha_m,
          ← traceOrthonormalBasis_apply (Nat.mul_pos ht hr) ha_m,
          (traceOrthonormalBasis (Nat.mul_pos ht hr) ha_m).inner_eq_ite]
        simp [show j₁ ≠ j₂ from fun h ↦ hp (congrArg (Prod.mk (some a₁)) h)]
      · rw [colEuclidean_zhangGeDict_some, colEuclidean_zhangGeDict_some,
          abs_inner_traceBasisVec ht hr a₁.2 a₂.2 (fun h ↦ ha (Subtype.ext h)) j₁ j₂, hpow]
  · refine ⟨(some 0, 0), (none, 0), fun h ↦ by simp at h, ?_⟩
    rw [colEuclidean_zhangGeDict_some, colEuclidean_zhangGeDict_none,
      abs_inner_traceBasisVec_basisFun, hpow]

private lemma one_div_two_pow_pow_lt_one {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    1 / ((2 ^ r : ℝ) ^ t) < 1 := by
  rw [show ((2 ^ r : ℝ) ^ t) = (2 ^ (t * r) : ℝ) by rw [← pow_mul, mul_comm r t],
    div_lt_one (by positivity)]
  exact_mod_cast Nat.one_lt_two_pow (Nat.mul_pos ht hr).ne'

/-- All columns of `zhangGeDict ht hr` are pairwise distinct. -/
theorem injective_colEuclidean_zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Function.Injective (zhangGeDict ht hr).colEuclidean :=
  Matrix.injective_colEuclidean_of_mutualCoherence_lt_one
    (isDictionary_zhangGeDict ht hr).norm_colEuclidean
    ((mutualCoherence_zhangGeDict ht hr).trans_lt (one_div_two_pow_pow_lt_one ht hr))

private lemma gribonval_nielsen_rhs_two_pow {t r : ℕ} (ht : 0 < t) :
    (1 + 1 / ((2 ^ r : ℕ) : ℝ)) * (1 / (1 / ((2 ^ r : ℝ) ^ t))) =
      (((2 ^ r) ^ t + (2 ^ r) ^ (t - 1) : ℕ) : ℝ) := by
  have hqt : ((2 ^ r : ℝ) ^ t) = (2 ^ r : ℝ) * (2 ^ r : ℝ) ^ (t - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel ht, pow_succ']
  push_cast; rw [hqt]; have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
  field_simp

/-- Exact spark `(zhangGeDict ht hr).spark = ((2 ^ r) ^ t + (2 ^ r) ^ (t - 1) : ℕ)`. -/
theorem spark_zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeDict ht hr).spark = (((2 ^ r) ^ t + (2 ^ r) ^ (t - 1) : ℕ) : ℕ∞) := by
  let m := t * r; have hm : 0 < m := Nat.mul_pos ht hr
  have hd : 0 < 2 * m := Nat.mul_pos zero_lt_two hm
  have hrm : r ∣ m := dvd_mul_left r t; have hmd : m ∣ 2 * m := dvd_mul_left m 2
  refine le_antisymm ?_ ?_
  · let S := traceNormSupportSet m r
    let Bker := (binarySubfieldFinset (2 * m) m).filter fun b ↦ relTraceSum r m b = 0
    let c : Option ↥(binarySubfield (2 * m) r) × GaloisField 2 (2 * m) → ℝ := fun p ↦
      match p.1 with | none => if p.2 ∈ S then -1 else 0 | some _ => if p.2 ∈ Bker then 1 else 0
    have h0Bker : (0 : GaloisField 2 (2 * m)) ∈ Bker :=
      Finset.mem_filter.mpr ⟨zero_mem_binarySubfieldFinset (2 * m) m, relTraceSum_zero r m⟩
    have hc_ne : c ≠ 0 := fun h0 ↦ by have h1 := congr_fun h0 (some 0, 0); simp [c, h0Bker] at h1
    have hDc : (zhangGeDict ht hr).mulVec c = 0 := by
      ext x
      rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_option]
      have hnone : ∑ z : GaloisField 2 (2 * m), zhangGeDict ht hr x (none, z) * c (none, z) =
          -((∑ z ∈ S, EuclideanSpace.basisFun (GaloisField 2 (2 * m)) ℝ z) x) := by
        simp only [zhangGeDict_def, Matrix.orthonormalBasisUnion_apply, zhangGeBasisFamily_none,
          c, mul_ite, mul_neg, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_neg_distrib, WithLp.ofLp_sum, Finset.sum_apply]; rfl
      have hsome : ∑ a : ↥(binarySubfield (2 * m) r),
            ∑ b : GaloisField 2 (2 * m), zhangGeDict ht hr x (some a, b) * c (some a, b) =
          (∑ a ∈ binarySubfieldFinset (2 * m) r, ∑ b ∈ Bker, traceBasisVec m a b) x := by
        simp only [zhangGeDict_def, Matrix.orthonormalBasisUnion_apply, zhangGeBasisFamily_some,
          traceOrthonormalBasis_apply, c, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
          Finset.univ_inter, WithLp.ofLp_sum, Finset.sum_apply]
        exact Finset.sum_bij (fun a _ ↦ a.1) (fun a _ ↦ mem_binarySubfieldFinset.mpr a.2)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun a ha ↦ ⟨⟨a, mem_binarySubfieldFinset.mp ha⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hdep := congr_fun
        (congrArg WithLp.ofLp (traceBasisVec_double_sum_sub_basisFun_sum_eq_zero hr hrm hm)) x
      simp only [WithLp.ofLp_sub, WithLp.ofLp_zero, Pi.sub_apply, Pi.zero_apply] at hdep
      rw [hnone, hsome]; linarith
    let Fnone : Finset (Option ↥(binarySubfield (2 * m) r) × GaloisField 2 (2 * m)) :=
      S.image (none, ·)
    let Fsome : Finset (Option ↥(binarySubfield (2 * m) r) × GaloisField 2 (2 * m)) :=
      ((Finset.univ : Finset ↥(binarySubfield (2 * m) r)) ×ˢ Bker).image fun p ↦ (some p.1, p.2)
    have hdisj : Disjoint Fnone Fsome := Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩; simp at hEq
    have hsupp : Function.support c = ((Fnone ∪ Fsome : Finset _) : Set _) := by
      ext ⟨k, z⟩; cases k <;> simp [c, Fnone, Fsome]
    have hcard_supp : (Function.support c).ncard = (2 ^ r) ^ t + (2 ^ r) ^ (t - 1) := by
      rw [hsupp, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
        Finset.card_image_of_injective _
          (fun _ _ h ↦ Prod.ext (Option.some.inj (Prod.mk.inj h).1) (Prod.mk.inj h).2),
        Finset.card_product, Finset.card_univ, Fintype.card_eq_nat_card,
        natCard_binarySubfield hd (dvd_trans hrm hmd), card_traceNormSupportSet_mul ht hr,
        card_filter_binarySubfieldFinset_relTraceSum_eq hd hrm hmd (Subfield.zero_mem _),
        mul_sub_self_eq_mul_sub_one, pow_mul, ← pow_succ', Nat.sub_add_cancel ht, add_comm]
    simpa only [hcard_supp] using Matrix.spark_le_of_mulVec_eq_zero hc_ne hDc
  · have hunion := isOrthonormalBasisUnion_zhangGeDict ht hr
    have hgn := Matrix.gribonval_nielsen_spark_bound Nat.one_le_two_pow hunion
    rw [mutualCoherence_zhangGeDict ht hr, gribonval_nielsen_rhs_two_pow ht] at hgn
    rw [← ENat.natCast_toNat (hunion.spark_ne_top (by have := Nat.one_le_two_pow (n := r); omega))]
    exact_mod_cast (by exact_mod_cast hgn :
      (2 ^ r) ^ t + (2 ^ r) ^ (t - 1) ≤ (zhangGeDict ht hr).spark.toNat)

/-- Natural-number spark of `zhangGeDict ht hr`. -/
theorem spark_toNat_zhangGeDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeDict ht hr).spark.toNat = (2 ^ r) ^ t + (2 ^ r) ^ (t - 1) := by
  rw [spark_zhangGeDict ht hr, ENat.toNat_natCast]

/-- `zhangGeDict ht hr` attains the Gribonval–Nielsen spark bound with equality. -/
theorem spark_toNat_zhangGeDict_eq_gribonval_nielsen {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    ((zhangGeDict ht hr).spark.toNat : ℝ) =
      (1 + 1 / ((2 ^ r : ℕ) : ℝ)) * (1 / (zhangGeDict ht hr).mutualCoherence) := by
  rw [spark_toNat_zhangGeDict ht hr, mutualCoherence_zhangGeDict ht hr,
    gribonval_nielsen_rhs_two_pow ht]

/-! ### 4. Transport to `Fin ((2 ^ r) ^ (2 * t))` and Main Theorems -/

private lemma inner_colEuclidean_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁] [Fintype m₂]
    (D : Matrix m₂ n₂ ℝ) (er : m₁ ≃ m₂) (ec : n₁ ≃ n₂) (j₁ j₂ : n₁) :
    ⟪(D.submatrix er ec).colEuclidean j₁, (D.submatrix er ec).colEuclidean j₂⟫_ℝ =
      ⟪D.colEuclidean (ec j₁), D.colEuclidean (ec j₂)⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]; exact er.sum_comp fun i ↦ ⟪D i (ec j₁), D i (ec j₂)⟫_ℝ

private lemma mutualCoherence_submatrix_equiv_of_norm_eq_one {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁]
    [Fintype m₂] {D : Matrix m₂ n₂ ℝ} (hD : ∀ j, ‖D.colEuclidean j‖ = 1) (er : m₁ ≃ m₂)
    (ec : n₁ ≃ n₂) (hsub : ∀ j, ‖(D.submatrix er ec).colEuclidean j‖ = 1) :
    (D.submatrix er ec).mutualCoherence = D.mutualCoherence :=
  le_antisymm
    ((Matrix.mutualCoherence_le_iff_of_norm_eq_one hsub (Matrix.mutualCoherence_nonneg D)).mpr
      fun i j hij ↦ (inner_colEuclidean_submatrix_equiv D er ec i j ▸
        Matrix.abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one hD (ec.injective.ne hij)))
    ((Matrix.mutualCoherence_le_iff_of_norm_eq_one hD (Matrix.mutualCoherence_nonneg _)).mpr
      fun i j hij ↦ by
        rw [← ec.apply_symm_apply i, ← ec.apply_symm_apply j,
          ← inner_colEuclidean_submatrix_equiv D er ec]
        exact Matrix.abs_inner_colEuclidean_le_mutualCoherence_of_norm_eq_one hsub
          (ec.symm.injective.ne hij))

private lemma spark_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    (D : Matrix m₂ n₂ ℝ) (er : m₁ ≃ m₂) (ec : n₁ ≃ n₂) :
    (D.submatrix er ec).spark = D.spark := by
  have hrow : (D.submatrix er id).spark = D.spark := le_antisymm
    (Matrix.le_spark_iff.mpr fun x hx hDx ↦ Matrix.spark_le_of_mulVec_eq_zero hx <|
      funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congr_fun hDx (er i))
    (Matrix.le_spark_iff.mpr fun x hx hDx ↦ Matrix.spark_le_of_mulVec_eq_zero hx <|
      funext fun i ↦ by simpa [Matrix.mulVec, dotProduct] using congr_fun hDx (er.symm i))
  rw [show D.submatrix er ec = (D.submatrix er id).submatrix id ec from rfl,
    Matrix.spark_submatrix_col_equiv, hrow]

private lemma isOrthonormalBasisUnion_submatrix_equiv {m₁ m₂ n₁ n₂ : Type*} [Fintype m₁]
    [Nonempty m₁] [Fintype m₂] {d : ℕ} {D : Matrix m₂ n₂ ℝ} (hD : D.IsOrthonormalBasisUnion d)
    (er : m₁ ≃ m₂) (ec : n₁ ≃ n₂) : (D.submatrix er ec).IsOrthonormalBasisUnion d := by
  classical
  obtain ⟨e, B, hB⟩ := hD
  let v : Fin d → m₁ → EuclideanSpace ℝ m₁ := fun k j ↦ WithLp.toLp 2 fun i ↦ B k (er j) (er i)
  have hv_on (k : Fin d) : Orthonormal ℝ (v k) := orthonormal_iff_ite.mpr fun j₁ j₂ ↦ by
    rw [PiLp.inner_apply, er.sum_comp (fun i ↦ ⟪B k (er j₁) i, B k (er j₂) i⟫_ℝ),
      ← PiLp.inner_apply, (B k).inner_eq_ite, er.injective.eq_iff]
  let B' : Fin d → OrthonormalBasis m₁ ℝ (EuclideanSpace ℝ m₁) := fun k ↦
    OrthonormalBasis.mk (hv_on k)
      ((hv_on k).linearIndependent.span_eq_top_of_card_eq_finrank finrank_euclideanSpace.symm).ge
  refine ⟨(Equiv.prodCongr (Equiv.refl (Fin d)) er).trans (e.trans ec.symm), B', fun k j ↦ ?_⟩
  ext i
  have hcol : D (er i) (e (k, er j)) = B k (er j) (er i) := by
    simpa only [Matrix.colEuclidean_apply] using
      congr_fun (congrArg WithLp.ofLp (hB k (er j))) (er i)
  simp [B', v, hcol]

/-- Row-index equivalence between `Fin ((2 ^ r) ^ (2 * t))` and `GaloisField 2 (2 * (t * r))`. -/
noncomputable def zhangGeRowEquiv {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Fin ((2 ^ r) ^ (2 * t)) ≃ GaloisField 2 (2 * (t * r)) :=
  have : NeZero (2 * (t * r)) := ⟨(Nat.mul_pos zero_lt_two (Nat.mul_pos ht hr)).ne'⟩
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, fintypeCard_two_of_neZero (2 * (t * r)), ← pow_mul]; congr 1; ring

/-- Column-index equivalence between `Fin ((2 ^ r + 1) * (2 ^ r) ^ (2 * t))` and
`Option ↥(binarySubfield (2 * (t * r)) r) × GaloisField 2 (2 * (t * r))`. -/
noncomputable def zhangGeColEquiv {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Fin ((2 ^ r + 1) * (2 ^ r) ^ (2 * t)) ≃
      Option ↥(binarySubfield (2 * (t * r)) r) × GaloisField 2 (2 * (t * r)) :=
  Fintype.equivOfCardEq <| by
    rw [Fintype.card_fin, Fintype.card_prod, card_option_binarySubfield ht hr,
      ← Fintype.card_congr (zhangGeRowEquiv ht hr), Fintype.card_fin]

/-- Standard `Fin`-indexed form of the `(2 ^ r + 1)`-basis trace dictionary. -/
noncomputable def zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Matrix (Fin ((2 ^ r) ^ (2 * t))) (Fin ((2 ^ r + 1) * (2 ^ r) ^ (2 * t))) ℝ :=
  (zhangGeDict ht hr).submatrix (zhangGeRowEquiv ht hr) (zhangGeColEquiv ht hr)

theorem zhangGeFinDict_def {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    zhangGeFinDict ht hr =
      (zhangGeDict ht hr).submatrix (zhangGeRowEquiv ht hr) (zhangGeColEquiv ht hr) := by rfl

@[simp, grind =]
theorem zhangGeFinDict_apply {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    (i : Fin ((2 ^ r) ^ (2 * t))) (j : Fin ((2 ^ r + 1) * (2 ^ r) ^ (2 * t))) :
    zhangGeFinDict ht hr i j =
      zhangGeDict ht hr (zhangGeRowEquiv ht hr i) (zhangGeColEquiv ht hr j) := by rfl

/-- `zhangGeFinDict ht hr` is a union of `2 ^ r + 1` orthonormal bases. -/
theorem isOrthonormalBasisUnion_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeFinDict ht hr).IsOrthonormalBasisUnion (2 ^ r + 1) :=
  have : Nonempty (Fin ((2 ^ r) ^ (2 * t))) := Fin.pos_iff_nonempty.mp (by positivity)
  isOrthonormalBasisUnion_submatrix_equiv (isOrthonormalBasisUnion_zhangGeDict ht hr)
    (zhangGeRowEquiv ht hr) (zhangGeColEquiv ht hr)

/-- `zhangGeFinDict ht hr` is a unit-column dictionary. -/
theorem isDictionary_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeFinDict ht hr).IsDictionary :=
  (isOrthonormalBasisUnion_zhangGeFinDict ht hr).isDictionary (Nat.le_add_left 1 (2 ^ r))

/-- The mutual coherence of `zhangGeFinDict ht hr` is `1 / (2 ^ r) ^ t`. -/
theorem mutualCoherence_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeFinDict ht hr).mutualCoherence = 1 / ((2 ^ r : ℝ) ^ t) :=
  (mutualCoherence_submatrix_equiv_of_norm_eq_one
    (isDictionary_zhangGeDict ht hr).norm_colEuclidean (zhangGeRowEquiv ht hr)
    (zhangGeColEquiv ht hr) (isDictionary_zhangGeFinDict ht hr).norm_colEuclidean).trans
    (mutualCoherence_zhangGeDict ht hr)

/-- All columns of `zhangGeFinDict ht hr` are pairwise distinct. -/
theorem injective_colEuclidean_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    Function.Injective (zhangGeFinDict ht hr).colEuclidean :=
  Matrix.injective_colEuclidean_of_mutualCoherence_lt_one
    (isDictionary_zhangGeFinDict ht hr).norm_colEuclidean
    ((mutualCoherence_zhangGeFinDict ht hr).trans_lt (one_div_two_pow_pow_lt_one ht hr))

/-- Exact spark `(zhangGeFinDict ht hr).spark = ((2 ^ r) ^ t + (2 ^ r) ^ (t - 1) : ℕ)`. -/
theorem spark_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeFinDict ht hr).spark = (((2 ^ r) ^ t + (2 ^ r) ^ (t - 1) : ℕ) : ℕ∞) :=
  (spark_submatrix_equiv (zhangGeDict ht hr) (zhangGeRowEquiv ht hr)
    (zhangGeColEquiv ht hr)).trans (spark_zhangGeDict ht hr)

/-- Natural-number spark of `zhangGeFinDict ht hr`. -/
theorem spark_toNat_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    (zhangGeFinDict ht hr).spark.toNat = (2 ^ r) ^ t + (2 ^ r) ^ (t - 1) := by
  rw [spark_zhangGeFinDict ht hr, ENat.toNat_natCast]

/-- `zhangGeFinDict ht hr` attains the Gribonval–Nielsen spark lower bound with equality. -/
theorem spark_toNat_zhangGeFinDict_eq_gribonval_nielsen {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    ((zhangGeFinDict ht hr).spark.toNat : ℝ) =
      (1 + 1 / ((2 ^ r : ℕ) : ℝ)) * (1 / (zhangGeFinDict ht hr).mutualCoherence) := by
  rw [spark_toNat_zhangGeFinDict ht hr, mutualCoherence_zhangGeFinDict ht hr,
    ← spark_toNat_zhangGeDict ht hr, ← mutualCoherence_zhangGeDict ht hr,
    spark_toNat_zhangGeDict_eq_gribonval_nielsen ht hr]

/-- For positive integers `t` and `r` with `q = 2 ^ r`, there exists a dictionary `D` in
`ℝ ^ (q ^ (2 * t))` formed by `q + 1` orthonormal bases with `D.spark = q ^ t + q ^ (t - 1)` and
`D.mutualCoherence = 1 / q ^ t`. -/
theorem exists_dictionary_orthonormalBasisUnion_spark_and_mutualCoherence
    {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    let q := 2 ^ r
    ∃ D : Matrix (Fin (q ^ (2 * t))) (Fin ((q + 1) * q ^ (2 * t))) ℝ,
      D.IsDictionary ∧ D.IsOrthonormalBasisUnion (q + 1) ∧
      D.spark = ((q ^ t + q ^ (t - 1) : ℕ) : ℕ∞) ∧ D.mutualCoherence = 1 / ((q : ℝ) ^ t) :=
  ⟨zhangGeFinDict ht hr, isDictionary_zhangGeFinDict ht hr,
    isOrthonormalBasisUnion_zhangGeFinDict ht hr, spark_zhangGeFinDict ht hr,
    by simpa using mutualCoherence_zhangGeFinDict ht hr⟩

/-- For positive integers `t` and `r` with `q = 2 ^ r`, there exists a `(q + 1)`-basis dictionary
in `ℝ ^ (q ^ (2 * t))` attaining the Gribonval–Nielsen spark bound with equality. -/
theorem exists_orthonormalBasisUnion_attaining_gribonval_nielsen
    {t r : ℕ} (ht : 0 < t) (hr : 0 < r) :
    let q := 2 ^ r
    ∃ D : Matrix (Fin (q ^ (2 * t))) (Fin ((q + 1) * q ^ (2 * t))) ℝ,
      D.IsDictionary ∧ D.IsOrthonormalBasisUnion (q + 1) ∧
      (D.spark.toNat : ℝ) = (1 + 1 / (q : ℝ)) * (1 / D.mutualCoherence) :=
  ⟨zhangGeFinDict ht hr, isDictionary_zhangGeFinDict ht hr,
    isOrthonormalBasisUnion_zhangGeFinDict ht hr,
    spark_toNat_zhangGeFinDict_eq_gribonval_nielsen ht hr⟩

/-- `ℓ₀` sparse-recovery uniqueness for `zhangGeFinDict ht hr` below half the spark. -/
theorem isSparsestRepresentation_unique_zhangGeFinDict {t r : ℕ} (ht : 0 < t) (hr : 0 < r)
    {v : Fin ((2 ^ r) ^ (2 * t)) → ℝ} {x₀ : Fin ((2 ^ r + 1) * (2 ^ r) ^ (2 * t)) → ℝ}
    (hv : (zhangGeFinDict ht hr).mulVec x₀ = v)
    (hsupp : ((Function.support x₀).ncard : ℝ) <
      (((2 ^ r) ^ t + (2 ^ r) ^ (t - 1) : ℕ) : ℝ) / 2) :
    (zhangGeFinDict ht hr).IsSparsestRepresentation v x₀ ∧
      ∀ x, (zhangGeFinDict ht hr).IsSparsestRepresentation v x → x = x₀ :=
  have : Nonempty (Fin ((2 ^ r) ^ (2 * t))) := Fin.pos_iff_nonempty.mp (by positivity)
  Matrix.isSparsestRepresentation_unique_of_lt_half_spark_toNat
    ((isOrthonormalBasisUnion_zhangGeFinDict ht hr).spark_ne_top
      (by have := Nat.one_le_two_pow (n := r); omega)) hv
    (by rwa [spark_toNat_zhangGeFinDict ht hr])

/-! ### 5. Concrete Witness in the `t = 3, r = 2` (`q = 4`) Regime -/

/-- Concrete dictionary at `t = 3, r = 2` (`q = 4`): a union of `5` orthonormal bases in
`EuclideanSpace ℝ (Fin 4096)` (`20480` unit columns). -/
noncomputable def zhangGeFinDictThreeTwo : Matrix (Fin 4096) (Fin 20480) ℝ :=
  zhangGeFinDict (by decide : 0 < 3) (by decide : 0 < 2)

theorem zhangGeFinDictThreeTwo_def :
    zhangGeFinDictThreeTwo = zhangGeFinDict (by decide : 0 < 3) (by decide : 0 < 2) := by rfl

/-- Parameter verification for `zhangGeFinDictThreeTwo`: `5` orthonormal bases in `ℝ ^ 4096`,
`spark = 80`, `mutualCoherence = 1 / 64`, and Gribonval–Nielsen equality `80 = (1 + 1/4) * 64`. -/
theorem isDictionary_and_spark_zhangGeFinDictThreeTwo :
    zhangGeFinDictThreeTwo.IsDictionary ∧ zhangGeFinDictThreeTwo.IsOrthonormalBasisUnion 5 ∧
      zhangGeFinDictThreeTwo.spark = 80 ∧ zhangGeFinDictThreeTwo.mutualCoherence = 1 / 64 ∧
      (zhangGeFinDictThreeTwo.spark.toNat : ℝ) =
        (1 + 1 / (4 : ℝ)) * (1 / zhangGeFinDictThreeTwo.mutualCoherence) := by
  have ht : 0 < 3 := by decide
  have hr : 0 < 2 := by decide
  rw [zhangGeFinDictThreeTwo_def]
  exact ⟨isDictionary_zhangGeFinDict ht hr, isOrthonormalBasisUnion_zhangGeFinDict ht hr,
    by simpa using spark_zhangGeFinDict ht hr,
    by rw [mutualCoherence_zhangGeFinDict ht hr]; norm_num,
    by simpa using spark_toNat_zhangGeFinDict_eq_gribonval_nielsen ht hr⟩

end Papers.arxiv_2401_15571
