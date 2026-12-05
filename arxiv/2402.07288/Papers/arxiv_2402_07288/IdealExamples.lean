module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "On large submodules in
   Hilbert C⁎-modules", arXiv:2402.07288, https://arxiv.org/abs/2402.07288, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128781. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2402_07288.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Thick Closed Right Ideals that Are Not Topologically Essential and Their Intersections

This module formalizes the concrete counterexamples in Sections 2 and 3 of Manuilov's paper
for closed right ideals in $A = C([0, 1], \mathbb{K})$, where $\mathbb{K}$ denotes the $C^*$-algebra
of compact operators on the separable Hilbert space $H = \ell^2(\mathbb{N}, \mathbb{C})$:

* Section 2 (Lemmas 2.2–2.4): given a dense sequence $\{t_i\}_{i \in \mathbb{N}} \subset [0, 1)$
  (explicitly instantiated by the odd dyadic rationals `dyadicSeq`), the closed right ideal
  `jumpIdeal seq = {x ∈ A | f · x ∈ A}` is characterized by the row-vanishing condition
  `x_{ij}(t_i) = 0` (`mem_jumpIdeal_iff`), is thick (`isThick_jumpIdeal`), and is not topologically
  essential (`not_isTopEssential_jumpIdeal`). We also formally record a counterexample
  (`mem_jumpIdeal_projBasis_of_eq_one`) showing that the row-vanishing characterization fails if
  $1$ belongs to the range of the sequence.
* Section 3 (Lemma 3.1): twisting `jumpIdeal seq` by an invertible bounded operator `cOp = 1 + bOp`
  with `‖bOp‖ < 1/2` yields a second thick closed right ideal `twistedIdeal seq` whose intersection
  with `jumpIdeal seq` fails to be thick (`not_isThick_inf_twistedIdeal`).

All proofs rely solely on standard Lean axioms.
-/

public section

open Filter Topology CStarModule CStarModule.AdjointableMap CStarModule.AdjointableEnd
open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2402_07288

/-! ### Canonical Carriers and Matrix Entries -/

/-- The compact unit interval `[0, 1] ⊆ ℝ`. -/
abbrev UnitInterval : Type := Set.Icc (0 : ℝ) 1

/-- The separable complex Hilbert space `ℓ²(ℕ, ℂ)`. -/
abbrev SepHilb : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- The `i`-th standard orthonormal basis vector of `SepHilb`. -/
noncomputable def basisVec (i : ℕ) : SepHilb := lp.single 2 i (1 : ℂ)

lemma basisVec_def (i : ℕ) : basisVec i = lp.single 2 i (1 : ℂ) := by rfl

@[simp]
lemma basisVec_apply (i j : ℕ) : basisVec i j = if j = i then 1 else 0 := by
  rw [basisVec_def, lp.single_apply, Pi.single_apply]

@[simp]
lemma norm_basisVec (i : ℕ) : ‖basisVec i‖ = 1 := by
  rw [basisVec_def, lp.norm_single (by norm_num : (0 : ENNReal) < 2)]
  simp

@[simp]
lemma inner_basisVec_left (i : ℕ) (v : SepHilb) : ⟪basisVec i, v⟫_ℂ = v i := by
  rw [basisVec_def, lp.inner_single_left]
  simp

@[simp]
lemma inner_basisVec_right (v : SepHilb) (j : ℕ) : ⟪v, basisVec j⟫_ℂ = star (v j) := by
  rw [basisVec_def, lp.inner_single_right]
  simp

lemma inner_basisVec (i j : ℕ) : ⟪basisVec i, basisVec j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_basisVec_left, basisVec_apply]

/-- The rank-one operator `w ↦ ⟪v, w⟫_ℂ • u` viewed as an element of `compactSubalgebra ℂ SepHilb`.
-/
noncomputable def rankOneOp (u v : SepHilb) : compactSubalgebra ℂ SepHilb :=
  ⟨rankOne ℂ u v, mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal u v)⟩

lemma rankOneOp_def (u v : SepHilb) :
    rankOneOp u v = ⟨rankOne ℂ u v, mem_compactSubalgebra_iff.mpr (rankOne_mem_compactIdeal u v)⟩ :=
  by rfl

@[simp]
lemma coe_rankOneOp (u v : SepHilb) :
    ((rankOneOp u v : compactSubalgebra ℂ SepHilb) : AdjointableEnd ℂ SepHilb) = rankOne ℂ u v :=
  by rfl

/-- The rank-one orthogonal projection onto `basisVec i`. -/
noncomputable def projBasis (i : ℕ) : compactSubalgebra ℂ SepHilb :=
  rankOneOp (basisVec i) (basisVec i)

lemma projBasis_def (i : ℕ) : projBasis i = rankOneOp (basisVec i) (basisVec i) := by rfl

lemma norm_projBasis_le (i : ℕ) : ‖projBasis i‖ ≤ 1 := by
  change ‖rankOne ℂ (basisVec i) (basisVec i)‖ ≤ 1
  calc ‖rankOne ℂ (basisVec i) (basisVec i)‖
      ≤ ‖basisVec i‖ * ‖basisVec i‖ := norm_rankOne_le _ _
    _ = 1 := by simp

/-- The `(i, j)`-th matrix entry `⟪basisVec i, T (basisVec j)⟫_ℂ` of a compact operator `T`. -/
noncomputable def matrixEntry (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) : ℂ :=
  ⟪basisVec i, T.1 (basisVec j)⟫_ℂ

lemma matrixEntry_def (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry T i j = ⟪basisVec i, T.1 (basisVec j)⟫_ℂ := by rfl

lemma matrixEntry_eq_apply (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry T i j = (T.1 (basisVec j)) i := by
  rw [matrixEntry_def, inner_basisVec_left]

@[simp]
lemma matrixEntry_zero (i j : ℕ) : matrixEntry 0 i j = 0 := by
  simp [matrixEntry_def]

@[simp]
lemma matrixEntry_add (S T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry (S + T) i j = matrixEntry S i j + matrixEntry T i j := by
  simp [matrixEntry_def]

@[simp]
lemma matrixEntry_sub (S T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry (S - T) i j = matrixEntry S i j - matrixEntry T i j := by
  simp [matrixEntry_def]

@[simp]
lemma matrixEntry_smul (c : ℂ) (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry (c • T) i j = c * matrixEntry T i j := by
  simp [matrixEntry_def]

@[simp]
lemma matrixEntry_rankOneOp (u v : SepHilb) (i j : ℕ) :
    matrixEntry (rankOneOp u v) i j = ⟪basisVec i, u⟫_ℂ * ⟪v, basisVec j⟫_ℂ := by
  rw [matrixEntry_def, coe_rankOneOp, rankOne_apply, inner_smul_right, mul_comm]

lemma matrixEntry_rankOneOp_mul (u v : SepHilb) (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry (rankOneOp u v * T) i j = ⟪v, T.1 (basisVec j)⟫_ℂ * u i := by
  rw [matrixEntry_def]
  have hmul : (rankOneOp u v * T).1 (basisVec j) = ⟪v, T.1 (basisVec j)⟫_ℂ • u := by
    change rankOne ℂ u v (T.1 (basisVec j)) = _
    exact rankOne_apply u v (T.1 (basisVec j))
  rw [hmul, inner_smul_right, inner_basisVec_left]

lemma matrixEntry_projBasis (k i j : ℕ) :
    matrixEntry (projBasis k) i j = if i = k ∧ j = k then 1 else 0 := by
  rw [projBasis_def, matrixEntry_rankOneOp, inner_basisVec, inner_basisVec]
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [hi, hj]
  · simp [hi, hj, Ne.symm hj]
  · simp [hi, hj]
  · simp [hi, hj]

lemma matrixEntry_projBasis_mul (k : ℕ) (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry (projBasis k * T) i j = if i = k then matrixEntry T k j else 0 := by
  rw [projBasis_def, matrixEntry_rankOneOp_mul, basisVec_apply, matrixEntry_def]
  by_cases hi : i = k <;> simp [hi]

lemma matrixEntry_mul_projBasis (T : compactSubalgebra ℂ SepHilb) (k i j : ℕ) :
    matrixEntry (T * projBasis k) i j = if j = k then matrixEntry T i k else 0 := by
  rw [matrixEntry_def]
  change ⟪basisVec i, (T.1 * rankOne ℂ (basisVec k) (basisVec k)) (basisVec j)⟫_ℂ = _
  have hmul : (T.1 * rankOne ℂ (basisVec k) (basisVec k)) (basisVec j) =
      ⟪basisVec k, basisVec j⟫_ℂ • T.1 (basisVec k) := by
    change T.1 (rankOne ℂ (basisVec k) (basisVec k) (basisVec j)) = _
    rw [rankOne_apply, map_smul]
  rw [hmul, inner_smul_right, inner_basisVec, matrixEntry_def]
  by_cases hj : j = k
  · simp [hj]
  · simp [hj, Ne.symm hj]

lemma norm_matrixEntry_le (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    ‖matrixEntry T i j‖ ≤ ‖T‖ := by
  rw [matrixEntry_def]
  calc ‖⟪basisVec i, T.1 (basisVec j)⟫_ℂ‖
      ≤ ‖basisVec i‖ * ‖T.1 (basisVec j)‖ := norm_inner_le_norm _ _
    _ = ‖T.1 (basisVec j)‖ := by rw [norm_basisVec, one_mul]
    _ ≤ ‖T.1‖ * ‖basisVec j‖ := T.1.toContinuousLinearMap.le_opNorm (basisVec j)
    _ = ‖T‖ := by rw [norm_basisVec, mul_one]; rfl

/-- The `(i, j)`-th matrix entry viewed as a continuous complex linear functional on compact
operators. -/
noncomputable def matrixEntryCLM (i j : ℕ) : compactSubalgebra ℂ SepHilb →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun T ↦ matrixEntry T i j
      map_add' := fun S T ↦ matrixEntry_add S T i j
      map_smul' := fun c T ↦ by simp [matrixEntry_smul] }
    1
    (fun T ↦ by simpa using norm_matrixEntry_le T i j)

@[simp]
lemma matrixEntryCLM_apply (i j : ℕ) (T : compactSubalgebra ℂ SepHilb) :
    matrixEntryCLM i j T = matrixEntry T i j := by rfl

lemma continuous_matrixEntry (i j : ℕ) :
    Continuous (fun T : compactSubalgebra ℂ SepHilb ↦ matrixEntry T i j) :=
  (matrixEntryCLM i j).continuous

lemma eq_zero_of_forall_matrixEntry_eq_zero {T : compactSubalgebra ℂ SepHilb}
    (h : ∀ i j : ℕ, matrixEntry T i j = 0) : T = 0 := by
  apply Subtype.ext
  apply AdjointableMap.ext
  intro x
  have hbasis : ∀ j : ℕ, T.1 (basisVec j) = 0 := by
    intro j
    ext i
    rw [← matrixEntry_eq_apply, h i j]
    rfl
  have hsum : HasSum (fun j : ℕ ↦ x j • basisVec j) x := by
    have hs := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top x
    refine hs.congr_fun fun j ↦ ?_
    rw [basisVec_def, ← lp.single_smul, smul_eq_mul, mul_one]
  have hTsum : HasSum (fun j : ℕ ↦ T.1 (x j • basisVec j)) (T.1 x) :=
    hsum.map T.1.toContinuousLinearMap.toLinearMap.toAddMonoidHom
      T.1.toContinuousLinearMap.continuous
  have hzero : HasSum (fun j : ℕ ↦ T.1 (x j • basisVec j)) 0 := by
    convert hasSum_zero with j
    rw [map_smul, hbasis j, smul_zero]
  exact hTsum.unique hzero

/-! ### Explicit Dense Sequence in `[0, 1)` -/

/-- Explicit enumeration of odd dyadic rationals `(2k + 1) / 2^(m + 1)` in `(0, 1) ⊆ [0, 1]`. -/
noncomputable def dyadicSeq (n : ℕ) : UnitInterval :=
  let m := Nat.log 2 (n + 1)
  let k := (n + 1) - 2 ^ m
  ⟨(2 * (k : ℝ) + 1) / (2 : ℝ) ^ (m + 1), by
    have hpow_le : 2 ^ m ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
    have hpow_lt : n + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
    have hk_lt : k < 2 ^ m := by
      have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
    constructor
    · positivity
    · rw [div_le_one hpos]
      have hk_nat : 2 * k + 1 ≤ 2 ^ (m + 1) := by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega
      exact_mod_cast hk_nat⟩

lemma dyadicSeq_val (n : ℕ) :
    (dyadicSeq n : ℝ) =
      (2 * (((n + 1) - 2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) + 1) /
        (2 : ℝ) ^ (Nat.log 2 (n + 1) + 1) := by
  rfl

lemma dyadicSeq_pos (n : ℕ) : 0 < (dyadicSeq n : ℝ) := by
  rw [dyadicSeq_val]
  positivity

lemma dyadicSeq_lt_one (n : ℕ) : (dyadicSeq n : ℝ) < 1 := by
  rw [dyadicSeq_val]
  set m := Nat.log 2 (n + 1)
  set k := (n + 1) - 2 ^ m
  have hpow_le : 2 ^ m ≤ n + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hpow_lt : n + 1 < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n + 1)
  have hk_lt : k < 2 ^ m := by
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m + 1) := by positivity
  rw [div_lt_one hpos]
  have hk_nat : 2 * k + 1 < 2 ^ (m + 1) := by
    have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega
  exact_mod_cast hk_nat

private lemma dyadicSeq_hit (m k : ℕ) (hk : k < 2 ^ m) :
    ∃ n : ℕ, (dyadicSeq n : ℝ) = (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (m + 1) := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  refine ⟨2 ^ m + k - 1, ?_⟩
  have hsucc : 2 ^ m + k - 1 + 1 = 2 ^ m + k := by omega
  have hlog : Nat.log 2 (2 ^ m + k) = m := by
    refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
    · omega
    · have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega
  rw [dyadicSeq_val, hsucc, hlog]
  have hsub : 2 ^ m + k - 2 ^ m = k := by omega
  rw [hsub]

/-- The sequence of odd dyadic rationals is dense in `[0, 1]`. -/
theorem denseRange_dyadicSeq : DenseRange dyadicSeq := by
  rw [Metric.denseRange_iff]
  intro t ε hε
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have h2m_one : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  have hm' : 1 / (2 : ℝ) ^ m < ε := by simpa [one_div, inv_pow] using hm
  let k : ℕ := min (Nat.floor ((t : ℝ) * (2 : ℝ) ^ m)) (2 ^ m - 1)
  have hk_lt : k < 2 ^ m := by omega
  obtain ⟨n, hn⟩ := dyadicSeq_hit m k hk_lt
  refine ⟨n, ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq, hn]
  have ht0 : (0 : ℝ) ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hbounds : (k : ℝ) / (2 : ℝ) ^ m ≤ (t : ℝ) ∧ (t : ℝ) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m := by
    by_cases hlt : (t : ℝ) < 1
    · have hprod_lt : (t : ℝ) * (2 : ℝ) ^ m < (2 ^ m : ℕ) := by
        simpa using mul_lt_mul_of_pos_right hlt h2m_pos
      have hfl_lt : Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) < 2 ^ m :=
        (Nat.floor_lt (by positivity)).mpr hprod_lt
      have hk_eq : k = Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) := by omega
      rw [hk_eq]
      exact ⟨(div_le_iff₀ h2m_pos).mpr (Nat.floor_le (by positivity)),
        (le_div_iff₀ h2m_pos).mpr (le_of_lt (Nat.lt_floor_add_one _))⟩
    · have ht_eq : (t : ℝ) = 1 := le_antisymm ht1 (not_lt.mp hlt)
      have hk_eq : k = 2 ^ m - 1 := by
        have hfl : Nat.floor ((t : ℝ) * (2 : ℝ) ^ m) = 2 ^ m := by
          rw [ht_eq, one_mul]
          exact_mod_cast Nat.floor_natCast (2 ^ m)
        omega
      rw [ht_eq, hk_eq, Nat.cast_sub h2m_one]
      simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
      exact ⟨(div_le_one h2m_pos).mpr (by linarith), (le_div_iff₀ h2m_pos).mpr (by linarith)⟩
  have hmid : (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (m + 1) =
      ((k : ℝ) / (2 : ℝ) ^ m + ((k : ℝ) + 1) / (2 : ℝ) ^ m) / 2 := by
    rw [pow_succ]; field_simp; ring
  have hhalf : (((k : ℝ) + 1) / (2 : ℝ) ^ m - (k : ℝ) / (2 : ℝ) ^ m) / 2 =
      1 / (2 : ℝ) ^ (m + 1) := by
    rw [pow_succ]; field_simp; ring
  have hdiff : |(t : ℝ) - (2 * (k : ℝ) + 1) / (2 : ℝ) ^ (m + 1)| ≤ 1 / (2 : ℝ) ^ (m + 1) := by
    rw [abs_le]
    have h1 := hbounds.1
    have h2 := hbounds.2
    constructor <;> linarith
  have hstep : 1 / (2 : ℝ) ^ (m + 1) < 1 / (2 : ℝ) ^ m := by
    rw [one_div_lt_one_div (by positivity) h2m_pos, pow_succ]
    linarith
  exact lt_of_le_of_lt hdiff (lt_trans hstep hm')

/-! ### Section 2: The Jump Function `f(t)` and the Closed Right Ideal `J` -/

/-- The discontinuous operator-valued function `f(t) = ∑' i, (1/2)^i χ_{[0, t_i]}(t) p_i`. -/
noncomputable def jumpFunc (seq : ℕ → UnitInterval) (t : UnitInterval) :
    compactSubalgebra ℂ SepHilb :=
  ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) • (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)

lemma jumpFunc_def (seq : ℕ → UnitInterval) (t : UnitInterval) :
    jumpFunc seq t =
      ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) • (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0) := by
  rfl

private lemma norm_inv_two_pow (i : ℕ) : ‖((2 : ℝ)⁻¹ ^ i : ℂ)‖ = (1 / 2 : ℝ) ^ i := by
  simp [one_div]

private lemma norm_jumpFunc_term_le (seq : ℕ → UnitInterval) (t : UnitInterval) (i : ℕ) :
    ‖((2 : ℝ)⁻¹ ^ i : ℂ) • (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)‖ ≤
      (1 / 2 : ℝ) ^ i := by
  rw [norm_smul, norm_inv_two_pow]
  split_ifs
  · calc (1 / 2 : ℝ) ^ i * ‖projBasis i‖ ≤ (1 / 2 : ℝ) ^ i * 1 :=
          mul_le_mul_of_nonneg_left (norm_projBasis_le i) (by positivity)
      _ = (1 / 2 : ℝ) ^ i := mul_one _
  · simp

private lemma summable_norm_jumpFunc_term (seq : ℕ → UnitInterval) (t : UnitInterval) :
    Summable fun i : ℕ ↦
      ‖((2 : ℝ)⁻¹ ^ i : ℂ) • (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)‖ :=
  Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_jumpFunc_term_le seq t)
    summable_geometric_two

private lemma summable_jumpFunc_term (seq : ℕ → UnitInterval) (t : UnitInterval) :
    Summable fun i : ℕ ↦
      ((2 : ℝ)⁻¹ ^ i : ℂ) • (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0) :=
  (summable_norm_jumpFunc_term seq t).of_norm

lemma norm_jumpFunc_le (seq : ℕ → UnitInterval) (t : UnitInterval) :
    ‖jumpFunc seq t‖ ≤ 2 := by
  rw [jumpFunc_def]
  calc ‖∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) •
        (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)‖
      ≤ ∑' i : ℕ, ‖((2 : ℝ)⁻¹ ^ i : ℂ) •
          (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)‖ :=
        norm_tsum_le_tsum_norm (summable_norm_jumpFunc_term seq t)
    _ ≤ ∑' i : ℕ, (1 / 2 : ℝ) ^ i :=
        Summable.tsum_le_tsum (norm_jumpFunc_term_le seq t)
          (summable_norm_jumpFunc_term seq t) summable_geometric_two
    _ = 2 := tsum_geometric_two

lemma jumpFunc_mul_eq_tsum (seq : ℕ → UnitInterval) (t : UnitInterval)
    (T : compactSubalgebra ℂ SepHilb) :
    jumpFunc seq t * T =
      ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) •
        (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i * T else 0) := by
  rw [jumpFunc_def]
  let mulR : compactSubalgebra ℂ SepHilb →L[ℂ] compactSubalgebra ℂ SepHilb :=
    (ContinuousLinearMap.mul ℂ (compactSubalgebra ℂ SepHilb)).flip T
  have hhas : HasSum (fun i : ℕ ↦ mulR (((2 : ℝ)⁻¹ ^ i : ℂ) •
      (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)))
      (mulR (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) •
        (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0))) :=
    (summable_jumpFunc_term seq t).hasSum.map mulR.toLinearMap.toAddMonoidHom mulR.continuous
  have heq : mulR (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) •
        (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)) =
      ∑' i : ℕ, mulR (((2 : ℝ)⁻¹ ^ i : ℂ) •
        (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)) := hhas.tsum_eq.symm
  change mulR _ = _
  rw [heq]
  congr 1
  funext i
  change (((2 : ℝ)⁻¹ ^ i : ℂ) •
    (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i else 0)) * T = _
  rw [smul_mul_assoc]
  split_ifs <;> simp

lemma matrixEntry_jumpFunc_mul (seq : ℕ → UnitInterval) (t : UnitInterval)
    (T : compactSubalgebra ℂ SepHilb) (i j : ℕ) :
    matrixEntry (jumpFunc seq t * T) i j =
      ((2 : ℝ)⁻¹ ^ i : ℂ) * (if (t : ℝ) ≤ (seq i : ℝ) then matrixEntry T i j else 0) := by
  rw [jumpFunc_mul_eq_tsum]
  have hsum : Summable fun k : ℕ ↦ ((2 : ℝ)⁻¹ ^ k : ℂ) •
      (if (t : ℝ) ≤ (seq k : ℝ) then projBasis k * T else 0) := by
    refine Summable.of_norm_bounded (summable_geometric_two.mul_right ‖T‖) fun k ↦ ?_
    rw [norm_smul, norm_inv_two_pow]
    split_ifs
    · calc (1 / 2 : ℝ) ^ k * ‖projBasis k * T‖
          ≤ (1 / 2 : ℝ) ^ k * (‖projBasis k‖ * ‖T‖) :=
            mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
        _ ≤ (1 / 2 : ℝ) ^ k * (1 * ‖T‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (norm_projBasis_le k) (norm_nonneg T)) (by positivity)
        _ = (1 / 2 : ℝ) ^ k * ‖T‖ := by rw [one_mul]
    · simp
  have hmap : HasSum (fun k : ℕ ↦ matrixEntryCLM i j (((2 : ℝ)⁻¹ ^ k : ℂ) •
      (if (t : ℝ) ≤ (seq k : ℝ) then projBasis k * T else 0)))
      (matrixEntryCLM i j (∑' k : ℕ, ((2 : ℝ)⁻¹ ^ k : ℂ) •
        (if (t : ℝ) ≤ (seq k : ℝ) then projBasis k * T else 0))) :=
    hsum.hasSum.map (matrixEntryCLM i j).toLinearMap.toAddMonoidHom (matrixEntryCLM i j).continuous
  rw [← matrixEntryCLM_apply, ← hmap.tsum_eq, tsum_eq_single i]
  · simp only [matrixEntryCLM_apply, matrixEntry_smul]
    split_ifs <;> simp [matrixEntry_projBasis_mul]
  · intro k hk
    simp only [matrixEntryCLM_apply, matrixEntry_smul]
    split_ifs
    · simp [matrixEntry_projBasis_mul, Ne.symm hk]
    · simp

/-- The right ideal `J = {x ∈ C([0, 1], 𝕂) | t ↦ f(t) * x(t) is continuous}`. -/
noncomputable def jumpIdeal (seq : ℕ → UnitInterval) :
    RightIdeal C(UnitInterval, compactSubalgebra ℂ SepHilb) where
  toSubmodule :=
    { carrier := {x | Continuous fun t ↦ jumpFunc seq t * x t}
      add_mem' := fun {x y} hx hy ↦ by
        change Continuous fun t ↦ jumpFunc seq t * (x t + y t)
        simp only [mul_add]
        exact Continuous.add hx hy
      zero_mem' := by
        change Continuous fun t ↦ jumpFunc seq t * 0
        simp only [mul_zero]
        exact continuous_const
      smul_mem' := fun c {x} hx ↦ by
        change Continuous fun t ↦ jumpFunc seq t * (c • x t)
        simp only [mul_smul_comm]
        exact Continuous.const_smul hx c }
  mul_mem_right' := fun {x} hx a ↦ by
    change Continuous fun t ↦ jumpFunc seq t * (x t * a t)
    simp only [← mul_assoc]
    exact hx.mul a.continuous

lemma mem_jumpIdeal_iff_continuous (seq : ℕ → UnitInterval)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    x ∈ jumpIdeal seq ↔ Continuous fun t ↦ jumpFunc seq t * x t := by rfl

/-- The right ideal `jumpIdeal seq` is closed in `C([0, 1], 𝕂)` for any sequence `seq`. -/
theorem isClosed_jumpIdeal (seq : ℕ → UnitInterval) :
    IsClosed (jumpIdeal seq : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u x hu hlim
  rw [SetLike.mem_coe, mem_jumpIdeal_iff_continuous]
  have hunif : TendstoUniformly (fun n t ↦ jumpFunc seq t * u n t)
      (fun t ↦ jumpFunc seq t * x t) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim (ε / 2) (half_pos hε)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn t
    rw [dist_eq_norm, ← mul_sub]
    calc ‖jumpFunc seq t * (x t - u n t)‖
        ≤ ‖jumpFunc seq t‖ * ‖x t - u n t‖ := norm_mul_le _ _
      _ ≤ 2 * ‖x - u n‖ := by
          refine mul_le_mul (norm_jumpFunc_le seq t) ?_ (norm_nonneg _) (by norm_num)
          simpa [ContinuousMap.sub_apply] using ContinuousMap.norm_coe_le_norm (x - u n) t
      _ = 2 * dist (u n) x := by rw [dist_comm, dist_eq_norm]
      _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left (hN n hn) (by norm_num)
      _ = ε := by ring
  exact hunif.continuous (Filter.Eventually.of_forall fun n ↦ hu n).frequently

/-! ### Erratum 1 Counterexample: Failure of Row-Vanishing Characterization when `seq i = 1` -/

/-- If `seq i = 1`, then the constant projection `projBasis i` belongs to `jumpIdeal seq` even
though its `(i, i)` matrix entry at `seq i` equals `1 ≠ 0`. -/
theorem mem_jumpIdeal_projBasis_of_eq_one {seq : ℕ → UnitInterval} {i : ℕ}
    (hi : (seq i : ℝ) = 1) :
    ContinuousMap.const UnitInterval (projBasis i) ∈ jumpIdeal seq ∧
      matrixEntry ((ContinuousMap.const UnitInterval (projBasis i)) (seq i)) i i = 1 := by
  constructor
  · rw [mem_jumpIdeal_iff_continuous]
    have hconst : (fun t : UnitInterval ↦
        jumpFunc seq t * (ContinuousMap.const UnitInterval (projBasis i)) t) =
          fun _ ↦ ((2 : ℝ)⁻¹ ^ i : ℂ) • projBasis i := by
      funext t
      rw [← sub_eq_zero]
      apply eq_zero_of_forall_matrixEntry_eq_zero
      intro r s
      rw [matrixEntry_sub, matrixEntry_jumpFunc_mul, ContinuousMap.const_apply,
        matrixEntry_smul, matrixEntry_projBasis]
      by_cases hr : r = i
      · subst hr
        have hle : (t : ℝ) ≤ (seq r : ℝ) := t.2.2.trans_eq hi.symm
        simp [hle]
      · simp [hr]
    rw [hconst]
    exact continuous_const
  · simp [matrixEntry_projBasis]

/-- Non-vacuity witness for Erratum 1: there exists a countable dense sequence `seq : ℕ → [0, 1]`
(with `seq 0 = 1`) for which the constant projection `projBasis 0` lies in `jumpIdeal seq` yet
its `(0, 0)` matrix entry at `seq 0` equals `1 ≠ 0`. -/
theorem exists_dense_seq_eq_one_mem_jumpIdeal :
    ∃ (seq : ℕ → UnitInterval) (i : ℕ), DenseRange seq ∧ (seq i : ℝ) = 1 ∧
      ContinuousMap.const UnitInterval (projBasis i) ∈ jumpIdeal seq ∧
      matrixEntry ((ContinuousMap.const UnitInterval (projBasis i)) (seq i)) i i = 1 := by
  let seq : ℕ → UnitInterval := fun n ↦ match n with
    | 0 => ⟨1, by norm_num⟩
    | k + 1 => dyadicSeq k
  have hdense : DenseRange seq := by
    refine denseRange_dyadicSeq.mono ?_
    rintro x ⟨k, rfl⟩
    exact ⟨k + 1, rfl⟩
  have h0 : (seq 0 : ℝ) = 1 := rfl
  obtain ⟨hmem, hent⟩ := mem_jumpIdeal_projBasis_of_eq_one (seq := seq) (i := 0) h0
  exact ⟨seq, 0, hdense, h0, hmem, hent⟩

/-! ### Lemma 2.2: Matrix-Entry Characterization of `jumpIdeal` -/

private lemma exists_right_approx_seq {t : UnitInterval} (hlt : (t : ℝ) < 1) :
    ∃ u : ℕ → UnitInterval, (∀ n, (t : ℝ) < (u n : ℝ)) ∧ Tendsto u atTop (𝓝 t) := by
  have hgap : 0 < 1 - (t : ℝ) := sub_pos.mpr hlt
  let u : ℕ → UnitInterval := fun n ↦
    ⟨(t : ℝ) + (1 - (t : ℝ)) / ((n : ℝ) + 2), by
      have hden : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hdiv_pos : 0 < (1 - (t : ℝ)) / ((n : ℝ) + 2) := by positivity
      have hdiv_le : (1 - (t : ℝ)) / ((n : ℝ) + 2) ≤ 1 - (t : ℝ) :=
        div_le_self hgap.le (by linarith)
      exact ⟨by linarith [t.2.1], by linarith⟩⟩
  refine ⟨u, fun n ↦ ?_, ?_⟩
  · change (t : ℝ) < (t : ℝ) + (1 - (t : ℝ)) / ((n : ℝ) + 2)
    have : 0 < (1 - (t : ℝ)) / ((n : ℝ) + 2) := by positivity
    linarith
  · rw [tendsto_subtype_rng]
    have h0 : Tendsto (fun n : ℕ ↦ (1 - (t : ℝ)) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add h0

/-- Characterization of `jumpIdeal seq` for sequences in `[0, 1)`: `x ∈ jumpIdeal seq` if and only
if the `i`-th row of `x` vanishes at `seq i` for all `i, j`. -/
theorem mem_jumpIdeal_iff {seq : ℕ → UnitInterval} (hlt : ∀ i, (seq i : ℝ) < 1)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    x ∈ jumpIdeal seq ↔ ∀ i j : ℕ, matrixEntry (x (seq i)) i j = 0 := by
  constructor
  · intro hx i j
    rw [mem_jumpIdeal_iff_continuous] at hx
    have hcont : Continuous fun t : UnitInterval ↦ matrixEntry (jumpFunc seq t * x t) i j :=
      (continuous_matrixEntry i j).comp hx
    obtain ⟨u, hu_gt, hu_lim⟩ := exists_right_approx_seq (hlt i)
    have hlim : Tendsto (fun n ↦ matrixEntry (jumpFunc seq (u n) * x (u n)) i j)
        atTop (𝓝 (matrixEntry (jumpFunc seq (seq i) * x (seq i)) i j)) :=
      (hcont.tendsto (seq i)).comp hu_lim
    have hzero : ∀ n, matrixEntry (jumpFunc seq (u n) * x (u n)) i j = 0 := by
      intro n
      rw [matrixEntry_jumpFunc_mul,
        ite_eq_right_iff.mpr (fun h ↦ (not_le.mpr (hu_gt n) h).elim), mul_zero]
    have hconst_lim : Tendsto (fun n ↦ matrixEntry (jumpFunc seq (u n) * x (u n)) i j)
        atTop (𝓝 (0 : ℂ)) := by
      simp only [hzero]
      exact tendsto_const_nhds
    have hval : matrixEntry (jumpFunc seq (seq i) * x (seq i)) i j = 0 :=
      tendsto_nhds_unique hlim hconst_lim
    rw [matrixEntry_jumpFunc_mul, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim)] at hval
    have hc_ne : ((2 : ℝ)⁻¹ ^ i : ℂ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hval).resolve_left hc_ne
  · intro hvanish
    rw [mem_jumpIdeal_iff_continuous]
    have hrew : (fun t : UnitInterval ↦ jumpFunc seq t * x t) =
        fun t : UnitInterval ↦ ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ i : ℂ) •
          (if (t : ℝ) ≤ (seq i : ℝ) then projBasis i * x t else 0) :=
      funext fun t ↦ jumpFunc_mul_eq_tsum seq t (x t)
    rw [hrew]
    refine continuous_tsum (u := fun i : ℕ ↦ (1 / 2 : ℝ) ^ i * ‖x‖) ?_
      (summable_geometric_two.mul_right ‖x‖) ?_
    · intro i
      have hif : Continuous fun t : UnitInterval ↦
          if (t : ℝ) ≤ (seq i : ℝ) then projBasis i * x t else 0 := by
        refine Continuous.if_le (continuous_const.mul x.continuous) continuous_const
          continuous_subtype_val continuous_const ?_
        intro t ht
        rw [Subtype.ext ht]
        apply eq_zero_of_forall_matrixEntry_eq_zero
        intro r s
        rw [matrixEntry_projBasis_mul]
        split_ifs with hr
        · exact hvanish i s
        · rfl
      exact hif.const_smul ((2 : ℝ)⁻¹ ^ i : ℂ)
    · intro i t
      rw [norm_smul, norm_inv_two_pow]
      split_ifs
      · calc (1 / 2 : ℝ) ^ i * ‖projBasis i * x t‖
            ≤ (1 / 2 : ℝ) ^ i * (‖projBasis i‖ * ‖x t‖) :=
              mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)
          _ ≤ (1 / 2 : ℝ) ^ i * (1 * ‖x‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul (norm_projBasis_le i) (ContinuousMap.norm_coe_le_norm x t)
                (norm_nonneg _) zero_le_one
          _ = (1 / 2 : ℝ) ^ i * ‖x‖ := by rw [one_mul]
      · simp

/-! ### Lemma 2.3: Thickness of `jumpIdeal` -/

/-- The closed right ideal `jumpIdeal seq` is thick whenever `seq` takes values in `[0, 1)`. -/
theorem isThick_jumpIdeal {seq : ℕ → UnitInterval} (hlt : ∀ i, (seq i : ℝ) < 1) :
    IsThickRightIdeal (jumpIdeal seq) := by
  rw [isThickRightIdeal_def]
  intro a ha
  refine ContinuousMap.ext fun t ↦ ?_
  apply eq_zero_of_forall_matrixEntry_eq_zero
  intro i j
  by_contra hne
  have hcont : Continuous fun s : UnitInterval ↦ matrixEntry (a s) i j :=
    (continuous_matrixEntry i j).comp a.continuous
  have hex : ∃ t₁ : UnitInterval, t₁ ≠ seq j ∧ matrixEntry (a t₁) i j ≠ 0 := by
    by_cases ht : t = seq j
    · subst ht
      obtain ⟨u, hu_gt, hu_lim⟩ := exists_right_approx_seq (hlt j)
      have hlim : Tendsto (fun n ↦ matrixEntry (a (u n)) i j) atTop
          (𝓝 (matrixEntry (a (seq j)) i j)) := (hcont.tendsto (seq j)).comp hu_lim
      obtain ⟨n, hn⟩ := (hlim.eventually (isOpen_ne.mem_nhds hne)).exists
      exact ⟨u n, fun h ↦ ne_of_gt (hu_gt n) (congrArg Subtype.val h), hn⟩
    · exact ⟨t, ht, hne⟩
  obtain ⟨t₁, ht₁_ne, ht₁_val⟩ := hex
  let g : C(UnitInterval, ℂ) :=
    ⟨fun s ↦ ((s : ℝ) - (seq j : ℝ) : ℂ),
      (Complex.continuous_ofReal.comp continuous_subtype_val).sub continuous_const⟩
  let x : C(UnitInterval, compactSubalgebra ℂ SepHilb) :=
    ⟨fun s ↦ g s • projBasis j, g.continuous.smul continuous_const⟩
  have hx : x ∈ jumpIdeal seq := by
    rw [mem_jumpIdeal_iff hlt]
    intro r s
    change matrixEntry (g (seq r) • projBasis j) r s = 0
    rw [matrixEntry_smul, matrixEntry_projBasis]
    by_cases hr : r = j
    · subst hr
      have hg0 : g (seq r) = 0 := by simp [g]
      simp [hg0]
    · simp [hr]
  have h0 : matrixEntry ((a * x) t₁) i j = 0 := by
    rw [ha x hx, ContinuousMap.zero_apply, matrixEntry_zero]
  have h1 : matrixEntry ((a * x) t₁) i j = g t₁ * matrixEntry (a t₁) i j := by
    change matrixEntry (a t₁ * (g t₁ • projBasis j)) i j = _
    rw [mul_smul_comm, matrixEntry_smul, matrixEntry_mul_projBasis,
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
  rw [h1] at h0
  have hg_ne : g t₁ ≠ 0 := by
    change ((t₁ : ℝ) : ℂ) - ((seq j : ℝ) : ℂ) ≠ 0
    rw [ne_eq, sub_eq_zero, Complex.ofReal_inj]
    exact fun h ↦ ht₁_ne (Subtype.ext h)
  exact ht₁_val ((mul_eq_zero.mp h0).resolve_left hg_ne)

/-! ### Lemma 2.4: `jumpIdeal` Is Not Topologically Essential -/

/-- Auxiliary geometric vector in `ℓ²(ℕ, ℂ)` with entries `v_i = 2⁻¹ ^ i`. -/
private noncomputable def geomHalfVec : SepHilb :=
  ⟨fun i : ℕ ↦ (2 : ℂ)⁻¹ ^ i, by
    change Memℓp (fun i : ℕ ↦ (2 : ℂ)⁻¹ ^ i) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    have hterm : (fun i : ℕ ↦ ‖((2 : ℂ)⁻¹ ^ i)‖ ^ (2 : ENNReal).toReal) =
        fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ i := by
      funext i
      rw [ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_inv, Complex.norm_ofNat,
        ← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [hterm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)⟩

private lemma geomHalfVec_apply (i : ℕ) : geomHalfVec i = (2 : ℂ)⁻¹ ^ i := by rfl

private lemma norm_geomHalfVec_sq : ‖geomHalfVec‖ ^ 2 = 4 / 3 := by
  have hhas := lp.hasSum_norm (p := 2) (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) geomHalfVec
  have hterm : (fun i : ℕ ↦ ‖geomHalfVec i‖ ^ (2 : ENNReal).toReal) =
      fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ i := by
    funext i
    rw [geomHalfVec_apply, ENNReal.toReal_ofNat, Real.rpow_two, norm_pow, norm_inv,
      Complex.norm_ofNat, ← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hterm, ENNReal.toReal_ofNat, Real.rpow_two] at hhas
  have hgeom : HasSum (fun i : ℕ ↦ (4 : ℝ)⁻¹ ^ i) (4 / 3) := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)
      (by norm_num : (4 : ℝ)⁻¹ < 1)
    convert h using 1
    norm_num
  exact hhas.unique hgeom

private lemma norm_geomHalfVec_pos : 0 < ‖geomHalfVec‖ := by
  by_contra h
  have h0 : ‖geomHalfVec‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
  have := norm_geomHalfVec_sq
  rw [h0] at this
  norm_num at this

private lemma norm_geomHalfVec_lt_two : ‖geomHalfVec‖ < 2 := by
  have hsq : ‖geomHalfVec‖ ^ 2 < 2 ^ 2 := by rw [norm_geomHalfVec_sq]; norm_num
  nlinarith [norm_nonneg geomHalfVec]

/-- Unit vector in `ℓ²(ℕ, ℂ)` with strictly nonzero coordinates. -/
private noncomputable def unitFullVec : SepHilb :=
  ((‖geomHalfVec‖⁻¹ : ℝ) : ℂ) • geomHalfVec

private lemma norm_unitFullVec : ‖unitFullVec‖ = 1 := by
  rw [unitFullVec, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_cancel₀ (ne_of_gt norm_geomHalfVec_pos)

private lemma inner_unitFullVec_self : ⟪unitFullVec, unitFullVec⟫_ℂ = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_unitFullVec]
  simp

private lemma unitFullVec_apply_ne_zero (i : ℕ) : unitFullVec i ≠ 0 := by
  change ((‖geomHalfVec‖⁻¹ : ℝ) : ℂ) * (2 : ℂ)⁻¹ ^ i ≠ 0
  refine mul_ne_zero ?_ (by positivity)
  rw [ne_eq, Complex.ofReal_eq_zero, inv_eq_zero]
  exact ne_of_gt norm_geomHalfVec_pos

/-- When `seq` is dense in `[0, 1)`, the closed right ideal `jumpIdeal seq` is not topologically
essential. -/
theorem not_isTopEssential_jumpIdeal {seq : ℕ → UnitInterval}
    (hlt : ∀ i, (seq i : ℝ) < 1) (hdense : DenseRange seq) :
    ¬ IsTopEssentialRightIdeal (jumpIdeal seq) := by
  rw [isTopEssentialRightIdeal_def]
  push Not
  let q : compactSubalgebra ℂ SepHilb := rankOneOp unitFullVec unitFullVec
  let qConst : C(UnitInterval, compactSubalgebra ℂ SepHilb) := ContinuousMap.const UnitInterval q
  have hq_idem : q * q = q := by
    apply Subtype.ext
    change (rankOne ℂ unitFullVec unitFullVec).comp (rankOne ℂ unitFullVec unitFullVec) =
      rankOne ℂ unitFullVec unitFullVec
    rw [rankOne_comp_rankOne, inner_unitFullVec_self, one_smul]
  have hqConst_idem : qConst * qConst = qConst := ContinuousMap.ext fun _ ↦ hq_idem
  let I : RightIdeal C(UnitInterval, compactSubalgebra ℂ SepHilb) :=
    RightIdeal.principalRight qConst
  have hI_mem : ∀ x, x ∈ I ↔ qConst * x = x := by
    intro x
    rw [RightIdeal.mem_principalRight]
    exact ⟨fun ⟨b, hb⟩ ↦ by rw [hb, ← mul_assoc, hqConst_idem], fun hx ↦ ⟨x, hx.symm⟩⟩
  have hI_closed : IsClosed (I : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) := by
    have hEq : (I : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) = {x | qConst * x = x} :=
      Set.ext hI_mem
    rw [hEq]
    exact isClosed_eq (continuous_const.mul continuous_id) continuous_id
  have hqConst_ne : qConst ≠ 0 := by
    intro h0
    have ht0 : UnitInterval := ⟨0, by norm_num, by norm_num⟩
    have hq0 : matrixEntry q 0 0 = 0 := by
      have := congrArg (fun f : C(UnitInterval, compactSubalgebra ℂ SepHilb) ↦
        matrixEntry (f ht0) 0 0) h0
      simpa [qConst] using this
    rw [matrixEntry_rankOneOp, inner_basisVec_left, inner_basisVec_right] at hq0
    rcases mul_eq_zero.mp hq0 with h | h
    · exact unitFullVec_apply_ne_zero 0 h
    · exact unitFullVec_apply_ne_zero 0 (star_eq_zero.mp h)
  refine ⟨I, hI_closed, ⟨qConst, (hI_mem qConst).mpr hqConst_idem, hqConst_ne⟩, ?_⟩
  intro y hyJ hyI
  have hy_eq : qConst * y = y := (hI_mem y).mp hyI
  have hy_entry : ∀ (t : UnitInterval) (i j : ℕ),
      matrixEntry (y t) i j = ⟪unitFullVec, (y t).1 (basisVec j)⟫_ℂ * unitFullVec i := by
    intro t i j
    have hyt : y t = q * y t :=
      (congrArg (fun f : C(UnitInterval, compactSubalgebra ℂ SepHilb) ↦ f t) hy_eq).symm
    conv_lhs => rw [hyt]
    exact matrixEntry_rankOneOp_mul unitFullVec unitFullVec (y t) i j
  have hy_row : ∀ i j : ℕ, matrixEntry (y (seq i)) i j = 0 := (mem_jumpIdeal_iff hlt y).mp hyJ
  have hy_dense_zero : ∀ (k i j : ℕ), matrixEntry (y (seq k)) i j = 0 := by
    intro k i j
    have hk0 : ⟪unitFullVec, (y (seq k)).1 (basisVec j)⟫_ℂ * unitFullVec k = 0 := by
      rw [← hy_entry (seq k) k j, hy_row k j]
    have hcoeff : ⟪unitFullVec, (y (seq k)).1 (basisVec j)⟫_ℂ = 0 :=
      (mul_eq_zero.mp hk0).resolve_right (unitFullVec_apply_ne_zero k)
    rw [hy_entry (seq k) i j, hcoeff, zero_mul]
  refine ContinuousMap.ext fun t ↦ ?_
  apply eq_zero_of_forall_matrixEntry_eq_zero
  intro i j
  have hfun : (fun s : UnitInterval ↦ matrixEntry (y s) i j) = fun _ ↦ (0 : ℂ) :=
    hdense.equalizer ((continuous_matrixEntry i j).comp y.continuous) continuous_const
      (funext fun k ↦ hy_dense_zero k i j)
  exact congrFun hfun t

/-- There exists a closed right ideal in `C([0, 1], 𝕂)` that is thick but not topologically
essential. -/
theorem exists_thick_not_topEssential_rightIdeal :
    ∃ (J : RightIdeal C(UnitInterval, compactSubalgebra ℂ SepHilb)),
      IsClosed (J : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) ∧
      IsThickRightIdeal J ∧
      ¬ IsTopEssentialRightIdeal J :=
  ⟨jumpIdeal dyadicSeq, isClosed_jumpIdeal dyadicSeq,
    isThick_jumpIdeal dyadicSeq_lt_one,
    not_isTopEssential_jumpIdeal dyadicSeq_lt_one denseRange_dyadicSeq⟩

/-! ### Section 3: Intersection of Two Thick Closed Right Ideals -/

/-- The vector `η ∈ ℓ²(ℕ, ℂ)` with entries `η_i = 4⁻¹ * 2⁻¹ ^ i`, satisfying `∑ |η_i|² < 1/2`
and `η_i ≠ 0` for all `i`. -/
noncomputable def etaVec : SepHilb := (4 : ℂ)⁻¹ • geomHalfVec

lemma etaVec_apply (i : ℕ) : etaVec i = (4 : ℂ)⁻¹ * (2 : ℂ)⁻¹ ^ i := by rfl

lemma etaVec_apply_ne_zero (i : ℕ) : etaVec i ≠ 0 := by
  rw [etaVec_apply]
  positivity

lemma norm_etaVec_lt_half : ‖etaVec‖ < 1 / 2 := by
  rw [etaVec, norm_smul, norm_inv, Complex.norm_ofNat]
  linarith [norm_geomHalfVec_lt_two]

/-- The rank-one compact operator `b = rankOne ℂ η e₀` whose first column is `η`. -/
noncomputable def bOp : AdjointableEnd ℂ SepHilb := rankOne ℂ etaVec (basisVec 0)

lemma bOp_def : bOp = rankOne ℂ etaVec (basisVec 0) := by rfl

lemma norm_bOp_lt_half : ‖bOp‖ < 1 / 2 := by
  rw [bOp_def]
  calc ‖rankOne ℂ etaVec (basisVec 0)‖
      ≤ ‖etaVec‖ * ‖basisVec 0‖ := norm_rankOne_le _ _
    _ = ‖etaVec‖ := by rw [norm_basisVec, mul_one]
    _ < 1 / 2 := norm_etaVec_lt_half

lemma bOp_mul_bOp : bOp * bOp = (4 : ℂ)⁻¹ • bOp := by
  rw [bOp_def]
  change (rankOne ℂ etaVec (basisVec 0)).comp (rankOne ℂ etaVec (basisVec 0)) = _
  rw [rankOne_comp_rankOne, inner_basisVec_left, etaVec_apply, pow_zero, mul_one,
    rankOne_smul_left]

/-- The invertible bounded operator `c = 1 + b ∈ 𝓛_ℂ(H)`. -/
noncomputable def cOp : AdjointableEnd ℂ SepHilb := 1 + bOp

lemma cOp_def : cOp = 1 + bOp := by rfl

/-- The explicit inverse `c⁻¹ = 1 - (4/5) • b` of `cOp`. -/
noncomputable def cOpInv : AdjointableEnd ℂ SepHilb := 1 - ((4 / 5 : ℂ)) • bOp

lemma cOpInv_def : cOpInv = 1 - ((4 / 5 : ℂ)) • bOp := by rfl

lemma cOp_mul_cOpInv : cOp * cOpInv = 1 := by
  rw [cOp_def, cOpInv_def, mul_sub, add_mul, add_mul, one_mul, mul_one,
    mul_smul_comm, mul_smul_comm, one_mul, bOp_mul_bOp, smul_smul]
  have hcoeff : (4 / 5 : ℂ) * (4 : ℂ)⁻¹ = (1 / 5 : ℂ) := by norm_num
  rw [hcoeff]
  have hcancel : bOp - ((4 / 5 : ℂ) • bOp + (1 / 5 : ℂ) • bOp) = 0 := by
    rw [← add_smul]
    have : (4 / 5 : ℂ) + 1 / 5 = 1 := by norm_num
    rw [this, one_smul, sub_self]
  calc 1 + bOp - ((4 / 5 : ℂ) • bOp + (1 / 5 : ℂ) • bOp)
      = 1 + (bOp - ((4 / 5 : ℂ) • bOp + (1 / 5 : ℂ) • bOp)) := by abel
    _ = 1 := by rw [hcancel, add_zero]

lemma cOpInv_mul_cOp : cOpInv * cOp = 1 := by
  rw [cOp_def, cOpInv_def, sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    smul_mul_assoc, bOp_mul_bOp, smul_smul]
  have hcoeff : (4 / 5 : ℂ) * (4 : ℂ)⁻¹ = (1 / 5 : ℂ) := by norm_num
  rw [hcoeff]
  have hcancel : bOp - ((4 / 5 : ℂ) • bOp + (1 / 5 : ℂ) • bOp) = 0 := by
    rw [← add_smul]
    have : (4 / 5 : ℂ) + 1 / 5 = 1 := by norm_num
    rw [this, one_smul, sub_self]
  calc 1 + bOp - ((4 / 5 : ℂ) • bOp + (1 / 5 : ℂ) • bOp)
      = 1 + (bOp - ((4 / 5 : ℂ) • bOp + (1 / 5 : ℂ) • bOp)) := by abel
    _ = 1 := by rw [hcancel, add_zero]

lemma isUnit_cOp : IsUnit cOp :=
  ⟨⟨cOp, cOpInv, cOp_mul_cOpInv, cOpInv_mul_cOp⟩, rfl⟩

/-- Left multiplication by a bounded adjointable operator preserves `compactSubalgebra ℂ SepHilb`.
-/
noncomputable def leftMulCompact (T : AdjointableEnd ℂ SepHilb)
    (K : compactSubalgebra ℂ SepHilb) : compactSubalgebra ℂ SepHilb :=
  ⟨T * K.1, mem_compactSubalgebra_iff.mpr
    ((compactIdeal ℂ SepHilb).mul_mem_left T K.1 (mem_compactSubalgebra_iff.mp K.2))⟩

@[simp]
lemma coe_leftMulCompact (T : AdjointableEnd ℂ SepHilb) (K : compactSubalgebra ℂ SepHilb) :
    ((leftMulCompact T K : compactSubalgebra ℂ SepHilb) : AdjointableEnd ℂ SepHilb) = T * K.1 :=
  by rfl

/-- Right multiplication by a bounded adjointable operator preserves `compactSubalgebra ℂ SepHilb`.
-/
noncomputable def rightMulCompact (T : AdjointableEnd ℂ SepHilb)
    (K : compactSubalgebra ℂ SepHilb) : compactSubalgebra ℂ SepHilb :=
  ⟨K.1 * T, mem_compactSubalgebra_iff.mpr
    ((compactIdeal ℂ SepHilb).mul_mem_right K.1 T (mem_compactSubalgebra_iff.mp K.2))⟩

@[simp]
lemma coe_rightMulCompact (T : AdjointableEnd ℂ SepHilb) (K : compactSubalgebra ℂ SepHilb) :
    ((rightMulCompact T K : compactSubalgebra ℂ SepHilb) : AdjointableEnd ℂ SepHilb) = K.1 * T :=
  by rfl

private lemma continuous_leftMulCompact (T : AdjointableEnd ℂ SepHilb) :
    Continuous (leftMulCompact T) :=
  continuous_induced_rng.mpr (continuous_const.mul continuous_subtype_val)

private lemma continuous_rightMulCompact (T : AdjointableEnd ℂ SepHilb) :
    Continuous (rightMulCompact T) :=
  continuous_induced_rng.mpr (continuous_subtype_val.mul continuous_const)

/-- Pointwise left multiplication on `C([0, 1], 𝕂)` by a constant operator `T ∈ 𝓛_ℂ(H)`. -/
noncomputable def leftMulCont (T : AdjointableEnd ℂ SepHilb)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    C(UnitInterval, compactSubalgebra ℂ SepHilb) :=
  ⟨fun t ↦ leftMulCompact T (x t), (continuous_leftMulCompact T).comp x.continuous⟩

@[simp]
lemma leftMulCont_apply (T : AdjointableEnd ℂ SepHilb)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) (t : UnitInterval) :
    leftMulCont T x t = leftMulCompact T (x t) := by rfl

/-- Pointwise right multiplication on `C([0, 1], 𝕂)` by a constant operator `T ∈ 𝓛_ℂ(H)`. -/
noncomputable def rightMulCont (T : AdjointableEnd ℂ SepHilb)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    C(UnitInterval, compactSubalgebra ℂ SepHilb) :=
  ⟨fun t ↦ rightMulCompact T (x t), (continuous_rightMulCompact T).comp x.continuous⟩

@[simp]
lemma rightMulCont_apply (T : AdjointableEnd ℂ SepHilb)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) (t : UnitInterval) :
    rightMulCont T x t = rightMulCompact T (x t) := by rfl

private lemma leftMulCont_add (T : AdjointableEnd ℂ SepHilb)
    (x y : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    leftMulCont T (x + y) = leftMulCont T x + leftMulCont T y :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_add T (x t).1 (y t).1)

private lemma leftMulCont_zero (T : AdjointableEnd ℂ SepHilb) : leftMulCont T 0 = 0 :=
  ContinuousMap.ext fun _ ↦ Subtype.ext (mul_zero T)

private lemma leftMulCont_smul (T : AdjointableEnd ℂ SepHilb) (c : ℂ)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    leftMulCont T (c • x) = c • leftMulCont T x :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_smul_comm c T (x t).1)

private lemma leftMulCont_mul_right (T : AdjointableEnd ℂ SepHilb)
    (x y : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    leftMulCont T (x * y) = leftMulCont T x * y :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_assoc T (x t).1 (y t).1).symm

private lemma leftMulCont_comp (S T : AdjointableEnd ℂ SepHilb)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    leftMulCont S (leftMulCont T x) = leftMulCont (S * T) x :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_assoc S T (x t).1).symm

private lemma leftMulCont_one (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    leftMulCont 1 x = x :=
  ContinuousMap.ext fun t ↦ Subtype.ext (one_mul (x t).1)

private lemma rightMulCont_comp (S T : AdjointableEnd ℂ SepHilb)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    rightMulCont T (rightMulCont S x) = rightMulCont (S * T) x :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_assoc (x t).1 S T)

private lemma rightMulCont_one (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    rightMulCont 1 x = x :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_one (x t).1)

private lemma mul_leftMulCont_eq_rightMulCont_mul (T : AdjointableEnd ℂ SepHilb)
    (a x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    a * leftMulCont T x = rightMulCont T a * x :=
  ContinuousMap.ext fun t ↦ Subtype.ext (mul_assoc (a t).1 T (x t).1).symm

private lemma continuous_leftMulCont (T : AdjointableEnd ℂ SepHilb) :
    Continuous (leftMulCont T) := by
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
  refine ⟨ε / (‖T‖ + 1), by positivity, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  have hle : ‖leftMulCont T y - leftMulCont T x‖ ≤ ‖T‖ * ‖y - x‖ := by
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    change ‖T * (y t).1 - T * (x t).1‖ ≤ ‖T‖ * ‖y - x‖
    rw [← mul_sub]
    calc ‖T * ((y t).1 - (x t).1)‖
        ≤ ‖T‖ * ‖(y t).1 - (x t).1‖ := norm_mul_le _ _
      _ ≤ ‖T‖ * ‖y - x‖ :=
          mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (y - x) t) (norm_nonneg T)
  calc ‖leftMulCont T y - leftMulCont T x‖
      ≤ ‖T‖ * ‖y - x‖ := hle
    _ ≤ (‖T‖ + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖T‖ + 1) * (ε / (‖T‖ + 1)) := mul_lt_mul_of_pos_left hy (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- The twisted right ideal `c⁻¹ J = {x ∈ C([0, 1], 𝕂) | c · x ∈ J}`. -/
noncomputable def twistedIdeal (seq : ℕ → UnitInterval) :
    RightIdeal C(UnitInterval, compactSubalgebra ℂ SepHilb) where
  toSubmodule :=
    { carrier := {x | leftMulCont cOp x ∈ jumpIdeal seq}
      add_mem' := fun {x y} hx hy ↦ by
        change leftMulCont cOp (x + y) ∈ jumpIdeal seq
        rw [leftMulCont_add]
        exact (jumpIdeal seq).add_mem hx hy
      zero_mem' := by
        change leftMulCont cOp 0 ∈ jumpIdeal seq
        rw [leftMulCont_zero]
        exact (jumpIdeal seq).zero_mem
      smul_mem' := fun c {x} hx ↦ by
        change leftMulCont cOp (c • x) ∈ jumpIdeal seq
        rw [leftMulCont_smul]
        exact (jumpIdeal seq).smul_mem c hx }
  mul_mem_right' := fun {x} hx a ↦ by
    change leftMulCont cOp (x * a) ∈ jumpIdeal seq
    rw [leftMulCont_mul_right]
    exact (jumpIdeal seq).mul_mem_right hx a

lemma mem_twistedIdeal_iff (seq : ℕ → UnitInterval)
    (x : C(UnitInterval, compactSubalgebra ℂ SepHilb)) :
    x ∈ twistedIdeal seq ↔ leftMulCont cOp x ∈ jumpIdeal seq := by rfl

/-- The twisted right ideal `twistedIdeal seq` is closed. -/
theorem isClosed_twistedIdeal (seq : ℕ → UnitInterval) :
    IsClosed (twistedIdeal seq : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) :=
  (isClosed_jumpIdeal seq).preimage (continuous_leftMulCont cOp)

/-- The twisted right ideal `twistedIdeal seq` is thick whenever `seq` takes values in `[0, 1)`. -/
theorem isThick_twistedIdeal {seq : ℕ → UnitInterval} (hlt : ∀ i, (seq i : ℝ) < 1) :
    IsThickRightIdeal (twistedIdeal seq) := by
  rw [isThickRightIdeal_def]
  intro a ha
  have hright : rightMulCont cOpInv a = 0 := by
    refine (isThickRightIdeal_def _).mp (isThick_jumpIdeal hlt) (rightMulCont cOpInv a) ?_
    intro y hy
    have hy' : leftMulCont cOpInv y ∈ twistedIdeal seq := by
      rw [mem_twistedIdeal_iff, leftMulCont_comp, cOp_mul_cOpInv, leftMulCont_one]
      exact hy
    rw [← mul_leftMulCont_eq_rightMulCont_mul]
    exact ha (leftMulCont cOpInv y) hy'
  calc a = rightMulCont 1 a := (rightMulCont_one a).symm
    _ = rightMulCont (cOpInv * cOp) a := by rw [cOpInv_mul_cOp]
    _ = rightMulCont cOp (rightMulCont cOpInv a) := (rightMulCont_comp cOpInv cOp a).symm
    _ = rightMulCont cOp 0 := by rw [hright]
    _ = 0 := ContinuousMap.ext fun _ ↦ Subtype.ext (zero_mul cOp)

/-- The intersection `(twistedIdeal seq) ∩ (jumpIdeal seq)` is not thick when `seq` is dense in
`[0, 1)`. -/
theorem not_isThick_inf_twistedIdeal {seq : ℕ → UnitInterval}
    (hlt : ∀ i, (seq i : ℝ) < 1) (hdense : DenseRange seq) :
    ¬ IsThickRightIdeal ((twistedIdeal seq).inf (jumpIdeal seq)) := by
  rw [isThickRightIdeal_def]
  push Not
  let z : C(UnitInterval, compactSubalgebra ℂ SepHilb) :=
    ContinuousMap.const UnitInterval (projBasis 0)
  have hz_ne : z ≠ 0 := by
    intro h0
    have ht0 : UnitInterval := ⟨0, by norm_num, by norm_num⟩
    have := congrArg (fun f : C(UnitInterval, compactSubalgebra ℂ SepHilb) ↦
      matrixEntry (f ht0) 0 0) h0
    simp [z, matrixEntry_projBasis] at this
  refine ⟨z, ?_, hz_ne⟩
  intro x hx
  rw [RightIdeal.mem_inf, mem_twistedIdeal_iff] at hx
  rcases hx with ⟨hyJ, hxJ⟩
  have hrow_y : ∀ i j : ℕ, matrixEntry (leftMulCont cOp x (seq i)) i j = 0 :=
    (mem_jumpIdeal_iff hlt (leftMulCont cOp x)).mp hyJ
  have hrow_x : ∀ i j : ℕ, matrixEntry (x (seq i)) i j = 0 :=
    (mem_jumpIdeal_iff hlt x).mp hxJ
  have hformula : ∀ (t : UnitInterval) (i j : ℕ),
      matrixEntry (leftMulCont cOp x t) i j =
        matrixEntry (x t) i j + matrixEntry (x t) 0 j * etaVec i := by
    intro t i j
    rw [matrixEntry_def, leftMulCont_apply, coe_leftMulCompact, cOp_def, add_mul, one_mul]
    change ⟪basisVec i, (x t).1 (basisVec j) + (bOp * (x t).1) (basisVec j)⟫_ℂ = _
    have hbmul : (bOp * (x t).1) (basisVec j) =
        ⟪basisVec 0, (x t).1 (basisVec j)⟫_ℂ • etaVec := by
      rw [bOp_def]
      change rankOne ℂ etaVec (basisVec 0) ((x t).1 (basisVec j)) = _
      exact rankOne_apply etaVec (basisVec 0) ((x t).1 (basisVec j))
    rw [hbmul, _root_.inner_add_right, inner_smul_right, matrixEntry_def, matrixEntry_def]
    simp only [inner_basisVec_left]
  have hfirst_dense : ∀ i j : ℕ, matrixEntry (x (seq i)) 0 j = 0 := by
    intro i j
    have h0 := hrow_y i j
    rw [hformula (seq i) i j, hrow_x i j, zero_add] at h0
    exact (mul_eq_zero.mp h0).resolve_right (etaVec_apply_ne_zero i)
  have hfirst_all : ∀ (t : UnitInterval) (j : ℕ), matrixEntry (x t) 0 j = 0 := by
    intro t j
    have hfun : (fun s : UnitInterval ↦ matrixEntry (x s) 0 j) = fun _ ↦ (0 : ℂ) :=
      hdense.equalizer ((continuous_matrixEntry 0 j).comp x.continuous) continuous_const
        (funext fun i ↦ hfirst_dense i j)
    exact congrFun hfun t
  refine ContinuousMap.ext fun t ↦ ?_
  apply eq_zero_of_forall_matrixEntry_eq_zero
  intro i j
  change matrixEntry (projBasis 0 * x t) i j = 0
  rw [matrixEntry_projBasis_mul]
  split_ifs with hi
  · exact hfirst_all t j
  · rfl

/-- There exist two thick closed right ideals in `C([0, 1], 𝕂)` whose intersection is not thick. -/
theorem exists_thick_rightIdeals_inf_not_thick :
    ∃ (I J : RightIdeal C(UnitInterval, compactSubalgebra ℂ SepHilb)),
      IsClosed (I : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) ∧
      IsClosed (J : Set C(UnitInterval, compactSubalgebra ℂ SepHilb)) ∧
      IsThickRightIdeal I ∧
      IsThickRightIdeal J ∧
      ¬ IsThickRightIdeal (I.inf J) :=
  ⟨twistedIdeal dyadicSeq, jumpIdeal dyadicSeq,
    isClosed_twistedIdeal dyadicSeq, isClosed_jumpIdeal dyadicSeq,
    isThick_twistedIdeal dyadicSeq_lt_one, isThick_jumpIdeal dyadicSeq_lt_one,
    not_isThick_inf_twistedIdeal dyadicSeq_lt_one denseRange_dyadicSeq⟩

end Papers.arxiv_2402_07288
