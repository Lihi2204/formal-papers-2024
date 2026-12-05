module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Pan, Hao Chen, Hongwei Liu, Shengwei
   Liu, "Optimal Few-GHW Linear Codes and Their Subcode Support Weight Distributions",
   arXiv:2408.10005 (v1), https://arxiv.org/abs/2408.10005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_10005/README.md.
-/

public import Papers.arxiv_2408_10005.ModifiedSolomonStifflerGHW
public import PaperLib.InformationTheory.GeneralizedHammingWeight.SubspaceIntersection

import PaperLib.InformationTheory.Coding.GriesmerSums
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Subcode Support Weight Distributions of Modified Solomon–Stiffler Codes (Section 4)

Formalization of Section 4 of Xu Pan, Hao Chen, Hongwei Liu, and Shengwei Liu, *"Optimal Few-GHW
Linear Codes and Their Subcode Support Weight Distributions"* (`arXiv:2408.10005v1`):

* **Lemma 4.1 (`\label{xx14}`)**: `lemma41a`, `lemma41b`, `lemma41c`, `lemma41d`.
* **Theorem 4.2(a)–(b),(d)–(e) (`\label{xxd4}`)**: `modifiedSolomonStifflerZ`,
  `modifiedSolomonStifflerSSWD`, `subcodeSupportWeightDist_modifiedSolomonStifflerCode`,
  `weightDistribution_modifiedSolomonStifflerCode_lt`,
  `weightDistribution_modifiedSolomonStifflerCode_eq`,
  `isRGriesmerCode_modifiedSolomonStifflerCode`, `exists_modifiedSolomonStifflerCode`.
* **Corollary 4.4 (`\label{3}`)**:
  `card_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le`,
  `ncard_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le`.
* **Example 4.5 (`\label{ee12}`) & Table 3 (`\label{t2}`)**: `example45Gen1`, `example45C1`,
  `example45Gen2`, `example45C2`, `example45_C1_parameters_and_table3`,
  `example45_C2_parameters_and_table3`, and `example45_C2_sswd_one_six_erratum` ($A_6^1(C_2) = 7$).

## Formalization notes

* In Theorem 4.2 (`\label{xxd4}`), Case IV of the proof table prints the multiplicity of
  $d + q^{u_2 - 1}$ as $q^{k - u_2} - q^{k - u_2 - u_3 + 1} - 1$ (true count:
  $q^{k - u_2} - q^{k + 1 - u_2 - u_3}$).
* Remark 4.3 (`main.tex` line 1266) claims $|\mathbf{Z}(q, m_{r,j})| < 2$ when $q \ge 4$, which
  fails at $q = 5, u_2 = 2, u_3 = 3, k = 5, r = 2, j = 715$
  (`modifiedSolomonStifflerZ 5 2 3 5 2 715 = {(0, 0, 1), (1, 1, 1)}` has cardinality $2$, verified
  by `Papers.arxiv_2408_10005.erratum_remark43_card_Z` in `SourceErrata.lean`).
* In Table 3 (`\label{t2}`) of Example 4.5 (`\label{ee12}`), $A_6^1(C_2)$ is printed as `[6,6]`,
  whereas the true value is $A_6^1(C_2) = 7$.
-/

@[expose] public section

open Finset Function Matrix InformationTheory TauCeti

namespace Papers.arxiv_2408_10005

/-! ### Triple subspace intersection formulas (`\label{xx14}`) -/

section Lemma41

/-- When $\dim_F(U_2 \sqcap U_3) = 0$ and $\dim_F U_2 + \dim_F U_3 = \dim_F E$, the number of
$(v_2 + v_3 + t)$-dimensional subspaces $V \le E$ with $\dim_F(U_2 \sqcap V) = v_2$ and
$\dim_F(U_3 \sqcap V) = v_3$ equals
$\binom{u_2 - v_2}{t}_q \binom{u_3 - v_3}{t}_q \binom{u_2}{v_2}_q \binom{u_3}{v_3}_q
\prod_{i=0}^{t-1}(q^t - q^i)$ for $t > 0$ and $\binom{u_2}{v_2}_q \binom{u_3}{v_3}_q$ for
$t = 0$. -/
theorem lemma41a {F E : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {U₂ U₃ : Submodule F E}
    (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 0)
    (hsum : Module.finrank F U₂ + Module.finrank F U₃ = Module.finrank F E)
    (v₂ v₃ t : ℕ) :
    let q := Fintype.card F
    let u₂ := Module.finrank F U₂
    let u₃ := Module.finrank F U₃
    Submodule.tripleSubspaceCount U₂ U₃ 0 v₂ v₃ (v₂ + v₃ + t) =
      if 0 < t then
        qBinom q (u₂ - v₂) t * qBinom q (u₃ - v₃) t *
          qBinom q u₂ v₂ * qBinom q u₃ v₃ * ∏ i ∈ Finset.range t, (q ^ t - q ^ i)
      else qBinom q u₂ v₂ * qBinom q u₃ v₃ := by
  simpa [Nat.card_eq_fintype_card] using
    Submodule.tripleSubspaceCount_eq_ite_of_isCompl (Submodule.finrank_eq_zero.mp hU₁)
      hsum v₂ v₃ t

/-- When $\dim_F(U_2 \sqcap U_3) = 0$, $v_2 \le \dim_F U_2$, $v_3 \le \dim_F U_3$, and
$v_2 + v_3 \le r$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 0\, v_2\, v_3\, r =
\sum_{t=0}^{\tilde{t}} q^{(u_2 + u_3 - v_2 - v_3 - t)(r - v_2 - v_3 - t)}
M^{0, u_2, u_3, u_2 + u_3}_{0, v_2, v_3, v_2 + v_3 + t}
\binom{k - u_2 - u_3}{r - v_2 - v_3 - t}_q,$$
where $\tilde{t} = \min\{u_2 - v_2, u_3 - v_3, r - v_2 - v_3\}$. -/
theorem lemma41b {F E : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {U₂ U₃ : Submodule F E}
    (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 0)
    {v₂ v₃ r : ℕ} (hv₂ : v₂ ≤ Module.finrank F U₂) (hv₃ : v₃ ≤ Module.finrank F U₃)
    (hvr : v₂ + v₃ ≤ r) :
    let q := Fintype.card F
    let u₂ := Module.finrank F U₂
    let u₃ := Module.finrank F U₃
    let k := Module.finrank F E
    Submodule.tripleSubspaceCount U₂ U₃ 0 v₂ v₃ r =
      ∑ t ∈ Finset.Icc 0 (min (u₂ - v₂) (min (u₃ - v₃) (r - v₂ - v₃))),
        q ^ ((u₂ + u₃ - v₂ - v₃ - t) * (r - v₂ - v₃ - t)) *
          (qBinom q (u₂ - v₂) t * qBinom q (u₃ - v₃) t *
            qBinom q u₂ v₂ * qBinom q u₃ v₃ * ∏ i ∈ Finset.range t, (q ^ t - q ^ i)) *
          qBinom q (k - u₂ - u₃) (r - v₂ - v₃ - t) := by
  simpa [Nat.card_eq_fintype_card] using
    Submodule.tripleSubspaceCount_eq_sum_of_inf_eq_bot (Submodule.finrank_eq_zero.mp hU₁)
      hv₂ hv₃ hvr

/-- When $\dim_F(U_2 \sqcap U_3) = 1$ and $1 \le v_2, v_3, r$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 1\, v_2\, v_3\, r =
M^{0, u_2 - 1, u_3 - 1, k - 1}_{0, v_2 - 1, v_3 - 1, r - 1}.$$ -/
theorem lemma41c {F E : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {U₂ U₃ : Submodule F E}
    (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 1)
    {v₂ v₃ r : ℕ} (hv₂ : 1 ≤ v₂) (hv₃ : 1 ≤ v₃) (hr : 1 ≤ r) :
    Submodule.tripleSubspaceCount U₂ U₃ 1 v₂ v₃ r =
      Submodule.tripleInterCount (Fintype.card F) 0 (Module.finrank F U₂ - 1)
        (Module.finrank F U₃ - 1) (Module.finrank F E - 1) 0 (v₂ - 1) (v₃ - 1) (r - 1) := by
  have hu₂ : 1 ≤ Module.finrank F U₂ := hU₁ ▸ Submodule.finrank_mono inf_le_left
  have hu₃ : 1 ≤ Module.finrank F U₃ := hU₁ ▸ Submodule.finrank_mono inf_le_right
  rw [Submodule.tripleSubspaceCount_eq_tripleInterCount U₂ U₃ hU₁.le 1 v₂ v₃ r,
    hU₁, Nat.card_eq_fintype_card, Submodule.tripleInterCount_def, Submodule.tripleInterCount_def]
  simp only [one_ne_zero, ↓reduceIte]
  have hiff : (1 ≤ 1 ∧ 1 ≤ v₂ ∧ 1 ≤ v₃ ∧ v₂ ≤ Module.finrank F U₂ ∧
      v₃ ≤ Module.finrank F U₃ ∧ v₂ + v₃ ≤ r + 1) ↔
      (0 ≤ 0 ∧ 0 ≤ v₂ - 1 ∧ 0 ≤ v₃ - 1 ∧ v₂ - 1 ≤ Module.finrank F U₂ - 1 ∧
      v₃ - 1 ≤ Module.finrank F U₃ - 1 ∧ (v₂ - 1) + (v₃ - 1) ≤ (r - 1) + 0) := by omega
  by_cases h : 1 ≤ 1 ∧ 1 ≤ v₂ ∧ 1 ≤ v₃ ∧ v₂ ≤ Module.finrank F U₂ ∧
      v₃ ≤ Module.finrank F U₃ ∧ v₂ + v₃ ≤ r + 1
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' ↦ h (hiff.mpr h'))]

/-- When $\dim_F(U_2 \sqcap U_3) = 1$,
$$\mathrm{tripleSubspaceCount}\, U_2\, U_3\, 0\, v_2\, v_3\, r =
q^r \, \mathrm{tripleSubspaceCount}\, U_2\, U_3\, 1\, (v_2 + 1)\, (v_3 + 1)\, (r + 1) =
q^r \, M^{0, u_2 - 1, u_3 - 1, k - 1}_{0, v_2, v_3, r}.$$ -/
theorem lemma41d {F E : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] {U₂ U₃ : Submodule F E}
    (hU₁ : Module.finrank F ↥(U₂ ⊓ U₃) = 1) (v₂ v₃ r : ℕ) :
    let q := Fintype.card F
    Submodule.tripleSubspaceCount U₂ U₃ 0 v₂ v₃ r =
      q ^ r * Submodule.tripleSubspaceCount U₂ U₃ 1 (v₂ + 1) (v₃ + 1) (r + 1) ∧
    q ^ r * Submodule.tripleSubspaceCount U₂ U₃ 1 (v₂ + 1) (v₃ + 1) (r + 1) =
      q ^ r * Submodule.tripleInterCount q 0 (Module.finrank F U₂ - 1)
        (Module.finrank F U₃ - 1) (Module.finrank F E - 1) 0 v₂ v₃ r := by
  refine ⟨by simpa [Nat.card_eq_fintype_card] using
    Submodule.tripleSubspaceCount_zero_eq_pow_mul hU₁ v₂ v₃ r, ?_⟩
  congr 1; simpa using lemma41c hU₁ (by omega : 1 ≤ v₂ + 1) (by omega : 1 ≤ v₃ + 1)
    (by omega : 1 ≤ r + 1)

end Lemma41

/-! ### Subcode support weight distributions (`\label{xxd4}`(d)) -/

section SubcodeSupportWeightDistribution

/-- Computable index set $\mathbf{Z}(q, m_{r,j})$ of triples $(v_1, v_2, v_3) \in \mathbb{N}^3$
parametrizing $(k - r)$-dimensional dual subspaces of weight $j$ for `modifiedSolomonStifflerCode`.
-/
def modifiedSolomonStifflerZ (q u₂ u₃ k r j : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Finset.range 2) ×ˢ (Finset.range (u₂ + 1)) ×ˢ (Finset.range (u₃ + 1))).filter fun v ↦
    max 0 (1 - r) ≤ v.1 ∧ v.1 ≤ min 1 (k - r) ∧
    max 0 (u₂ - r) ≤ v.2.1 ∧ v.2.1 ≤ min u₂ (k - r) ∧
    max 0 (u₃ - r) ≤ v.2.2 ∧ v.2.2 ≤ min u₃ (k - r) ∧
    v.1 ≤ v.2.1 ∧ v.2.1 - v.1 ≤ u₂ - 1 ∧ v.1 ≤ v.2.2 ∧ v.2.2 - v.1 ≤ u₃ - 1 ∧
    v.2.1 + v.2.2 ≤ k - r + v.1 ∧
    (q ^ k - q ^ (k - r)) / (q - 1) + (q ^ v.2.1 - 1) / (q - 1) +
        (q ^ v.2.2 - 1) / (q - 1) + 1 =
      j + (q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) + (q ^ v.1 - 1) / (q - 1)

/-- Defining equation for `modifiedSolomonStifflerZ`. -/
theorem modifiedSolomonStifflerZ_def (q u₂ u₃ k r j : ℕ) :
    modifiedSolomonStifflerZ q u₂ u₃ k r j =
      ((Finset.range 2) ×ˢ (Finset.range (u₂ + 1)) ×ˢ (Finset.range (u₃ + 1))).filter fun v ↦
        max 0 (1 - r) ≤ v.1 ∧ v.1 ≤ min 1 (k - r) ∧
        max 0 (u₂ - r) ≤ v.2.1 ∧ v.2.1 ≤ min u₂ (k - r) ∧
        max 0 (u₃ - r) ≤ v.2.2 ∧ v.2.2 ≤ min u₃ (k - r) ∧
        v.1 ≤ v.2.1 ∧ v.2.1 - v.1 ≤ u₂ - 1 ∧ v.1 ≤ v.2.2 ∧ v.2.2 - v.1 ≤ u₃ - 1 ∧
        v.2.1 + v.2.2 ≤ k - r + v.1 ∧
        (q ^ k - q ^ (k - r)) / (q - 1) + (q ^ v.2.1 - 1) / (q - 1) +
            (q ^ v.2.2 - 1) / (q - 1) + 1 =
          j + (q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) + (q ^ v.1 - 1) / (q - 1) := rfl

/-- Membership characterization for `modifiedSolomonStifflerZ`. -/
@[simp]
theorem mem_modifiedSolomonStifflerZ (q u₂ u₃ k r j : ℕ) (v : ℕ × ℕ × ℕ) :
    v ∈ modifiedSolomonStifflerZ q u₂ u₃ k r j ↔
      max 0 (1 - r) ≤ v.1 ∧ v.1 ≤ min 1 (k - r) ∧
      max 0 (u₂ - r) ≤ v.2.1 ∧ v.2.1 ≤ min u₂ (k - r) ∧
      max 0 (u₃ - r) ≤ v.2.2 ∧ v.2.2 ≤ min u₃ (k - r) ∧
      v.1 ≤ v.2.1 ∧ v.2.1 - v.1 ≤ u₂ - 1 ∧ v.1 ≤ v.2.2 ∧ v.2.2 - v.1 ≤ u₃ - 1 ∧
      v.2.1 + v.2.2 ≤ k - r + v.1 ∧
      (q ^ k - q ^ (k - r)) / (q - 1) + (q ^ v.2.1 - 1) / (q - 1) + (q ^ v.2.2 - 1) / (q - 1) + 1 =
        j + (q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) + (q ^ v.1 - 1) / (q - 1) := by
  rw [modifiedSolomonStifflerZ_def, Finset.mem_filter, Finset.mem_product, Finset.mem_product,
    Finset.mem_range, Finset.mem_range, Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun ⟨h1, h1', h2, h2', h3, h3', rest⟩ ↦
    ⟨⟨by omega, by omega, by omega⟩, h1, h1', h2, h2', h3, h3', rest⟩⟩

/-- Computable $r$-subcode support weight distribution $A_j^r(C)$ for the modified
Solomon–Stiffler code. -/
def modifiedSolomonStifflerSSWD (q u₂ u₃ k r j : ℕ) : ℕ :=
  ∑ v ∈ modifiedSolomonStifflerZ q u₂ u₃ k r j,
    Submodule.tripleInterCount q 1 u₂ u₃ k v.1 v.2.1 v.2.2 (k - r)

/-- Defining equation for `modifiedSolomonStifflerSSWD`. -/
theorem modifiedSolomonStifflerSSWD_def (q u₂ u₃ k r j : ℕ) :
    modifiedSolomonStifflerSSWD q u₂ u₃ k r j =
      ∑ v ∈ modifiedSolomonStifflerZ q u₂ u₃ k r j,
        Submodule.tripleInterCount q 1 u₂ u₃ k v.1 v.2.1 v.2.2 (k - r) := rfl

private lemma finrank_inf_sub_le_of_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {A B : Submodule F V} (hAB : A ≤ B) (W : Submodule F V) :
    Module.finrank F ↥(A ⊓ W) ≤ Module.finrank F ↥(B ⊓ W) ∧
      Module.finrank F ↥(B ⊓ W) - Module.finrank F ↥(A ⊓ W) ≤
        Module.finrank F B - Module.finrank F A := by
  have hle := Submodule.finrank_mono (inf_le_inf_right W hAB)
  have hinf : A ⊓ (B ⊓ W) = A ⊓ W := by rw [← inf_assoc, inf_eq_left.mpr hAB]
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq A (B ⊓ W)
  have hdim_sup : Module.finrank F ↥(A ⊔ (B ⊓ W)) ≤ Module.finrank F B :=
    Submodule.finrank_mono (sup_le hAB inf_le_left)
  rw [hinf] at hsup; exact ⟨hle, by omega⟩

private lemma pow_sub_one_add_pow_sub_one_le {q : ℕ} (hq : 1 ≤ q) (a b : ℕ) :
    (q ^ a - 1) + (q ^ b - 1) ≤ q ^ (a + b) - 1 := by
  have ha := Nat.one_le_pow a q hq; have hb := Nat.one_le_pow b q hq
  have hab := Nat.one_le_pow (a + b) q hq
  zify [ha, hb, hab]; rw [pow_add]; nlinarith

private lemma q_quot_pair_add_le {q v₁ v₂ v₃ m : ℕ} (hq : 2 ≤ q) (hv₁ : v₁ ≤ 1)
    (h12 : v₁ ≤ v₂) (h13 : v₁ ≤ v₃) (hsum : v₂ + v₃ ≤ m + v₁) :
    (q ^ v₂ - 1) / (q - 1) + (q ^ v₃ - 1) / (q - 1) ≤
      (q ^ m - 1) / (q - 1) + (q ^ v₁ - 1) / (q - 1) := by
  have hmul : ∀ x : ℕ, (q - 1) * ((q ^ x - 1) / (q - 1)) = q ^ x - 1 := fun x ↦ by
    rw [pow_sub_one_div_sub_one_eq_sum_range hq, InformationTheory.sub_one_mul_sum_range_pow]
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < q - 1)
  rw [Nat.mul_add, Nat.mul_add, hmul v₂, hmul v₃, hmul m, hmul v₁]
  rcases Nat.eq_zero_or_pos v₁ with rfl | hv₁_pos
  · simp only [pow_zero, Nat.sub_self, add_zero]
    exact (pow_sub_one_add_pow_sub_one_le (by omega) v₂ v₃).trans
      (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) (by omega)) 1)
  · obtain rfl : v₁ = 1 := by omega
    rw [pow_one]
    have hsum' : (v₂ - 1) + (v₃ - 1) ≤ m - 1 := by omega
    have hmul_q := Nat.mul_le_mul_left q
      ((pow_sub_one_add_pow_sub_one_le (by omega : 1 ≤ q) (v₂ - 1) (v₃ - 1)).trans
        (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by omega) hsum') 1))
    have hq_eq : ∀ x : ℕ, 1 ≤ x → q * (q ^ (x - 1) - 1) = q ^ x - q := fun x hx ↦ by
      rw [Nat.mul_sub_left_distrib, mul_one, ← pow_succ', Nat.sub_add_cancel hx]
    rw [Nat.mul_add, hq_eq v₂ h12, hq_eq v₃ h13, hq_eq m (by omega)] at hmul_q
    have := Nat.one_le_pow v₂ q (by omega); have := Nat.one_le_pow v₃ q (by omega)
    have := Nat.one_le_pow m q (by omega); have := Nat.le_self_pow (by omega : v₂ ≠ 0) q
    have := Nat.le_self_pow (by omega : v₃ ≠ 0) q; have := Nat.le_self_pow (by omega : m ≠ 0) q
    omega

private lemma mss_col_le_card_arith {q u₂ u₃ k r v₁ v₂ v₃ : ℕ} (hq : 2 ≤ q)
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hv₁ : v₁ ≤ 1) (h12 : v₁ ≤ v₂) (hv₂_ge : u₂ - r ≤ v₂) (hv₃_ge : u₃ - r ≤ v₃) :
    (q ^ (k - r) - 1) / (q - 1) + (q ^ v₁ - 1) / (q - 1) -
        (q ^ v₂ - 1) / (q - 1) - (q ^ v₃ - 1) / (q - 1) ≤
      (q ^ k - 1) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - 1) / (q - 1) + 1 := by
  have hv₂_mono := pow_sub_one_div_sub_one_mono hq hv₂_ge
  have hv₃_mono := pow_sub_one_div_sub_one_mono hq hv₃_ge
  have h1 : (q ^ u₂ - q ^ (u₂ - r)) / (q - 1) + (q ^ u₃ - q ^ (u₃ - r)) / (q - 1) ≤
      (q ^ k - q ^ (k - r)) / (q - 1) := by
    by_cases hru₂ : r < u₂
    · have hlt := pow_sub_add_pow_sub_lt hq (by omega : 1 ≤ u₂ - r + 1)
        (by omega : u₂ - r + 1 < u₃ - r + 1) (by omega : u₃ - r + 1 < k - r + 1)
      simp only [Nat.add_sub_cancel] at hlt
      have hmul : ∀ a b : ℕ, a ≤ b → (q ^ b - q ^ a) / (q - 1) =
          q ^ a * ∑ i ∈ Finset.range (b - a), q ^ i := fun a b hab ↦ by
        rw [show q ^ b - q ^ a = q ^ a * (q ^ (b - a) - 1) by
          rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, Nat.add_sub_of_le hab],
          ← InformationTheory.sub_one_mul_sum_range_pow q (b - a),
          show q ^ a * ((q - 1) * ∑ i ∈ Finset.range (b - a), q ^ i) =
            (q - 1) * (q ^ a * ∑ i ∈ Finset.range (b - a), q ^ i) by ring,
          Nat.mul_div_cancel_left _ (by omega)]
      rw [hmul _ _ (by omega), hmul _ _ (by omega), hmul _ _ (by omega),
        show k - (k - r) = r by omega, show u₂ - (u₂ - r) = r by omega,
        show u₃ - (u₃ - r) = r by omega, ← Nat.add_mul]
      exact Nat.mul_le_mul_right _ hlt.le
    · rw [show u₂ - r = 0 by omega, pow_zero]
      have hmul : ∀ a b : ℕ, a ≤ b → (q - 1) * ((q ^ b - q ^ a) / (q - 1)) = q ^ b - q ^ a :=
        fun a b hab ↦ by
          have hb : (q - 1) * ((q ^ b - 1) / (q - 1)) = q ^ b - 1 := by
            rw [pow_sub_one_div_sub_one_eq_sum_range hq,
              InformationTheory.sub_one_mul_sum_range_pow]
          have ha : (q - 1) * ((q ^ a - 1) / (q - 1)) = q ^ a - 1 := by
            rw [pow_sub_one_div_sub_one_eq_sum_range hq,
              InformationTheory.sub_one_mul_sum_range_pow]
          have := Nat.one_le_pow a q (by omega)
          have := Nat.pow_le_pow_right (n := q) (by omega) hab
          rw [pow_sub_pow_div_sub_one_eq_sub hq hab, Nat.mul_sub_left_distrib, hb, ha]; omega
      have hu₂_mul : (q - 1) * ((q ^ u₂ - 1) / (q - 1)) = q ^ u₂ - 1 := by
        rw [pow_sub_one_div_sub_one_eq_sum_range hq, InformationTheory.sub_one_mul_sum_range_pow]
      refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < q - 1)
      rw [Nat.mul_add, hu₂_mul, hmul (u₃ - r) u₃ (by omega), hmul (k - r) k (by omega)]
      have pa : q ^ u₂ ≤ q ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have pb : q ^ u₃ ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have pc : q ^ (k - r) ≤ q ^ (k - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      have pd : 2 * q ^ (k - 2) ≤ q ^ (k - 1) := by
        calc 2 * q ^ (k - 2) ≤ q * q ^ (k - 2) := Nat.mul_le_mul_right _ hq
          _ = q ^ (k - 1) := by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega]
      have pe : 2 * q ^ (k - 1) ≤ q ^ k := by
        calc 2 * q ^ (k - 1) ≤ q * q ^ (k - 1) := Nat.mul_le_mul_right _ hq
          _ = q ^ k := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      have := Nat.one_le_pow u₂ q (by omega); have := Nat.one_le_pow (u₃ - r) q (by omega)
      have := Nat.pow_le_pow_right (n := q) (by omega) (Nat.sub_le u₃ r)
      have := Nat.pow_le_pow_right (n := q) (by omega) (Nat.sub_le k r)
      omega
  rw [pow_sub_pow_div_sub_one_eq_sub hq (Nat.sub_le k r),
    pow_sub_pow_div_sub_one_eq_sub hq (Nat.sub_le u₂ r),
    pow_sub_pow_div_sub_one_eq_sub hq (Nat.sub_le u₃ r)] at h1
  have hle_u := pow_div_add_pow_div_le hq (hu₂₃.trans hu₃k) hu₃k
  have hk_mono := pow_sub_one_div_sub_one_mono hq (Nat.sub_le k r)
  have hu₂_mono := pow_sub_one_div_sub_one_mono hq (Nat.sub_le u₂ r)
  have hu₃_mono := pow_sub_one_div_sub_one_mono hq (Nat.sub_le u₃ r)
  have hv₁_bound : (q ^ v₁ - 1) / (q - 1) ≤ 1 := by
    rcases (by omega : v₁ = 0 ∨ v₁ = 1) with rfl | rfl
    · simp
    · rw [pow_one, Nat.div_self (by omega)]
  have hv₁₂_mono := pow_sub_one_div_sub_one_mono hq h12
  by_cases hru₂ : r < u₂
  · omega
  · have : (q ^ (u₂ - r) - 1) / (q - 1) = 0 := by rw [show u₂ - r = 0 by omega]; simp
    omega

private lemma mss_weight_eq_iff {q u₂ u₃ k r j v₁ v₂ v₃ : ℕ} (hq : 2 ≤ q)
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hr1 : 1 ≤ r) (hrk : r ≤ k)
    (hv₁ : v₁ ≤ 1) (h12 : v₁ ≤ v₂) (h13 : v₁ ≤ v₃)
    (hv₂_ge : u₂ - r ≤ v₂) (hv₃_ge : u₃ - r ≤ v₃) (hsum : v₂ + v₃ ≤ k - r + v₁) :
    ((q ^ k - 1) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - 1) / (q - 1) + 1) -
      ((q ^ (k - r) - 1) / (q - 1) + (q ^ v₁ - 1) / (q - 1) -
        (q ^ v₂ - 1) / (q - 1) - (q ^ v₃ - 1) / (q - 1)) = j ↔
    (q ^ k - q ^ (k - r)) / (q - 1) + (q ^ v₂ - 1) / (q - 1) +
        (q ^ v₃ - 1) / (q - 1) + 1 =
      j + (q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) + (q ^ v₁ - 1) / (q - 1) := by
  have hle_u := pow_div_add_pow_div_le hq (hu₂₃.trans hu₃k) hu₃k
  have hle_v := q_quot_pair_add_le hq hv₁ h12 h13 hsum
  have hcol_le := mss_col_le_card_arith hq hu₂1 hu₂₃ hu₃k hr1 hrk hv₁ h12 hv₂_ge hv₃_ge
  have hk_sub := pow_sub_pow_div_sub_one_eq_sub hq (Nat.sub_le k r)
  have hk_mono := pow_sub_one_div_sub_one_mono hq (Nat.sub_le k r)
  omega

/-- For $1 < u_2 < u_3 < k$ with $u_2 + u_3 \le k + 1$ and $1 \le r \le k$, the $r$-subcode
support weight distribution of `modifiedSolomonStifflerCode F u₂ u₃ k` equals
`modifiedSolomonStifflerSSWD (Fintype.card F) u₂ u₃ k r j`. -/
theorem subcodeSupportWeightDist_modifiedSolomonStifflerCode (F : Type*) [Field F] [Fintype F]
    {u₂ u₃ k r j : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k)
    (hsum : u₂ + u₃ ≤ k + 1) (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j =
      modifiedSolomonStifflerSSWD (Fintype.card F) u₂ u₃ k r j := by
  classical
  set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hk1 : 1 ≤ k := by omega
  have hdim := finrank_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
  have hcard := card_modifiedSolomonStifflerIdx F (by omega) (by omega) (by omega) hu₃k hsum
  have hG : (modifiedSolomonStifflerCode F u₂ u₃ k).IsGeneratorMatrix
      (modifiedSolomonStifflerGen F u₂ u₃ k) := Matrix.isGeneratorMatrix_generatedBy _
  have hli : LinearIndependent F (modifiedSolomonStifflerGen F u₂ u₃ k).row := by
    have hinj := injective_vecMulLinear_modifiedSolomonStifflerGen F hu₂1 hu₂₃ hu₃k hsum
    refine Fintype.linearIndependent_iff.mpr fun a ha i ↦ ?_
    have hvec : (modifiedSolomonStifflerGen F u₂ u₃ k).vecMulLinear a = 0 := by
      ext p; rw [Matrix.vecMulLinear_apply, Matrix.vecMul_eq_sum]; exact congrFun ha p
    exact congrFun (hinj (hvec.trans (map_zero _).symm)) i
  rw [subcodeSupportWeightDist_eq_card_filter_euclideanDual hG hli (by rw [hdim]; exact hrk) j,
    Fintype.card_fin]
  let S_W : Finset (Submodule F (Fin k → F)) := Finset.univ.filter fun W ↦
    Module.finrank F W = k - r ∧ Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) -
      colMemSubspaceCount (modifiedSolomonStifflerGen F u₂ u₃ k) W = j
  let φ : Submodule F (Fin k → F) → ℕ × ℕ × ℕ := fun W ↦
    (Module.finrank F ↥(mssSubspace1 F k ⊓ W), Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W),
      Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W))
  have hU₁_eq : mssSubspace2 F u₂ k ⊓ mssSubspace3 F u₃ k = mssSubspace1 F k :=
    mssSubspace2_inf_mssSubspace3 F (by omega) hu₃k.le hsum
  have hmaps : ∀ W ∈ S_W, φ W ∈ modifiedSolomonStifflerZ q u₂ u₃ k r j := by
    intro W hW
    obtain ⟨hWdim, hWj⟩ := (Finset.mem_filter.mp hW).2
    rw [mem_modifiedSolomonStifflerZ]
    have hdim_bounds : ∀ U : Submodule F (Fin k → F),
        Module.finrank F U - r ≤ Module.finrank F ↥(U ⊓ W) ∧
          Module.finrank F ↥(U ⊓ W) ≤ min (Module.finrank F U) (k - r) := fun U ↦ by
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq U W
      have hle : Module.finrank F ↥(U ⊔ W) ≤ k := by
        simpa [Module.finrank_fin_fun] using Submodule.finrank_mono (le_top : U ⊔ W ≤ ⊤)
      exact ⟨by omega, le_min (Submodule.finrank_mono inf_le_left)
        ((Submodule.finrank_mono inf_le_right).trans hWdim.le)⟩
    have hb1 := hdim_bounds (mssSubspace1 F k)
    rw [finrank_mssSubspace1 F hk1] at hb1
    have hb2 := hdim_bounds (mssSubspace2 F u₂ k)
    rw [finrank_mssSubspace2 F (by omega : u₂ ≤ k)] at hb2
    have hb3 := hdim_bounds (mssSubspace3 F u₃ k)
    rw [finrank_mssSubspace3 F (by omega : 1 ≤ u₃) hu₃k.le] at hb3
    obtain ⟨h12, h12_sub⟩ := finrank_inf_sub_le_of_le (hU₁_eq ▸ inf_le_left) W
    obtain ⟨h13, h13_sub⟩ := finrank_inf_sub_le_of_le (hU₁_eq ▸ inf_le_right) W
    rw [finrank_mssSubspace1 F hk1, finrank_mssSubspace2 F (by omega)] at h12_sub
    rw [finrank_mssSubspace1 F hk1, finrank_mssSubspace3 F (by omega) hu₃k.le] at h13_sub
    have hv₂₃_sum : (φ W).2.1 + (φ W).2.2 ≤ k - r + (φ W).1 := by
      have hdisj : (mssSubspace2 F u₂ k ⊓ W) ⊓ (mssSubspace3 F u₃ k ⊓ W) =
          mssSubspace1 F k ⊓ W := by rw [← hU₁_eq]; ac_rfl
      have hsup := Submodule.finrank_sup_add_finrank_inf_eq
        (mssSubspace2 F u₂ k ⊓ W) (mssSubspace3 F u₃ k ⊓ W)
      have hleW : Module.finrank F ↥((mssSubspace2 F u₂ k ⊓ W) ⊔ (mssSubspace3 F u₃ k ⊓ W)) ≤
          k - r := hWdim ▸ Submodule.finrank_mono (sup_le inf_le_right inf_le_right)
      rw [hdisj] at hsup; dsimp only [φ] at hsup ⊢; omega
    have hcol := colMemSubspaceCount_modifiedSolomonStifflerGen (F := F) (by omega) hu₃k.le hsum W
    rw [hWdim] at hcol; rw [hcard, hcol] at hWj
    have hwt := (mss_weight_eq_iff hq hu₂1 hu₂₃ hu₃k hr1 hrk
      (by omega) h12 h13 hb2.1 hb3.1 hv₂₃_sum).mp hWj
    exact ⟨by dsimp only [φ]; omega, by dsimp only [φ]; omega,
      by dsimp only [φ]; omega, by dsimp only [φ]; omega,
      by dsimp only [φ]; omega, by dsimp only [φ]; omega,
      h12, h12_sub, h13, h13_sub, hv₂₃_sum, hwt⟩
  change S_W.card = modifiedSolomonStifflerSSWD q u₂ u₃ k r j
  rw [Finset.card_eq_sum_card_fiberwise hmaps, modifiedSolomonStifflerSSWD_def]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  obtain ⟨_, hv1', hv2, _, hv3, _, h12, _, h13, _, hv23, hwt⟩ :=
    (mem_modifiedSolomonStifflerZ q u₂ u₃ k r j v).mp hv
  have hfilt : (S_W.filter fun W ↦ φ W = v) =
      Finset.univ.filter fun W : Submodule F (Fin k → F) ↦
        Module.finrank F W = k - r ∧
          Module.finrank F ↥((mssSubspace2 F u₂ k ⊓ mssSubspace3 F u₃ k) ⊓ W) = v.1 ∧
          Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = v.2.1 ∧
          Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = v.2.2 := by
    ext W; simp only [S_W, φ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hU₁_eq]
    refine ⟨fun ⟨⟨hWdim, _⟩, hφ⟩ ↦ ?_, fun ⟨hWdim, hw1, hw2, hw3⟩ ↦ ?_⟩
    · rcases v with ⟨a, b, c⟩
      obtain ⟨rfl, rfl, rfl⟩ : Module.finrank F ↥(mssSubspace1 F k ⊓ W) = a ∧
          Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ W) = b ∧
          Module.finrank F ↥(mssSubspace3 F u₃ k ⊓ W) = c := by simpa [Prod.mk.injEq] using hφ
      exact ⟨hWdim, rfl, rfl, rfl⟩
    · have hcol := colMemSubspaceCount_modifiedSolomonStifflerGen (F := F) (by omega) hu₃k.le hsum W
      rw [hWdim, hw1, hw2, hw3] at hcol
      exact ⟨⟨hWdim, by
        rw [hcard, hcol]
        exact (mss_weight_eq_iff hq hu₂1 hu₂₃ hu₃k hr1 hrk
          (by omega) h12 h13 (by omega) (by omega) hv23).mpr hwt⟩,
        by ext <;> simp [hw1, hw2, hw3]⟩
  rw [hfilt,
    ← Nat.subtype_card _ fun W ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ W)),
    ← Submodule.tripleSubspaceCount_def]
  have hU₁_dim : Module.finrank F ↥(mssSubspace2 F u₂ k ⊓ mssSubspace3 F u₃ k) = 1 := by
    rw [hU₁_eq, finrank_mssSubspace1 F hk1]
  have hcnt := Submodule.tripleSubspaceCount_eq_tripleInterCount
    (mssSubspace2 F u₂ k) (mssSubspace3 F u₃ k) hU₁_dim.le v.1 v.2.1 v.2.2 (k - r)
  rwa [hU₁_dim, finrank_mssSubspace2 F (by omega), finrank_mssSubspace3 F (by omega) hu₃k.le,
    Module.finrank_fin_fun, Nat.card_eq_fintype_card] at hcnt

end SubcodeSupportWeightDistribution

/-! ### Weight distributions (Theorem 4.2(a)–(b), `\label{xxd4}`(a)–(b)) -/

section WeightDistribution

private lemma mss_Z_one_eq {q u₂ u₃ k w : ℕ} (hq : 2 ≤ q) (hu₂1 : 1 < u₂)
    (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    let d := q ^ (k - 1) - q ^ (u₂ - 1) - q ^ (u₃ - 1)
    modifiedSolomonStifflerZ q u₂ u₃ k 1 w =
      if w = d then {(1, u₂ - 1, u₃ - 1)}
      else if w = d + 1 then {(0, u₂ - 1, u₃ - 1)}
      else if w = d + q ^ (u₂ - 1) then {(1, u₂, u₃ - 1)}
      else if w = d + q ^ (u₃ - 1) then {(1, u₂ - 1, u₃)}
      else if u₂ + u₃ < k + 1 ∧ w = d + q ^ (u₂ - 1) + q ^ (u₃ - 1) then {(1, u₂, u₃)}
      else ∅ := by
  intro d
  have hk_div : (q ^ k - q ^ (k - 1)) / (q - 1) = q ^ (k - 1) := by
    rw [pow_sub_pow_div_sub_one_eq_sub hq (by omega : k - 1 ≤ k)]
    exact pow_sub_one_div_sub_pred hq (by omega)
  have := pow_sub_one_div_sub_pred hq (by omega : 1 ≤ u₂)
  have := pow_sub_one_div_sub_pred hq (by omega : 1 ≤ u₃)
  have hq1_div : (q ^ 1 - 1) / (q - 1) = 1 := by rw [pow_one]; exact Nat.div_self (by omega)
  have hq0_div : (q ^ 0 - 1) / (q - 1) = 0 := by simp
  have := pow_sub_add_pow_sub_lt hq (by omega : 1 ≤ u₂) hu₂₃ hu₃k
  have := Nat.one_lt_pow (by omega : u₂ - 1 ≠ 0) (by omega : 1 < q)
  have := Nat.pow_lt_pow_right (by omega : 1 < q) (by omega : u₂ - 1 < u₃ - 1)
  have := pow_sub_one_div_sub_one_mono hq (by omega : u₂ - 1 ≤ u₂)
  have := pow_sub_one_div_sub_one_mono hq (by omega : u₃ - 1 ≤ u₃)
  have hiff : ∀ v : ℕ × ℕ × ℕ, v ∈ modifiedSolomonStifflerZ q u₂ u₃ k 1 w ↔
      (v = (0, u₂ - 1, u₃ - 1) ∧ w = d + 1) ∨ (v = (1, u₂ - 1, u₃ - 1) ∧ w = d) ∨
      (v = (1, u₂, u₃ - 1) ∧ w = d + q ^ (u₂ - 1)) ∨
      (v = (1, u₂ - 1, u₃) ∧ w = d + q ^ (u₃ - 1)) ∨
      (v = (1, u₂, u₃) ∧ u₂ + u₃ < k + 1 ∧ w = d + q ^ (u₂ - 1) + q ^ (u₃ - 1)) := by
    rintro ⟨v1, v2, v3⟩; rw [mem_modifiedSolomonStifflerZ]; dsimp only
    refine ⟨?_, ?_⟩
    · rintro ⟨hv1, hv1', hv2, hv2', hv3, hv3', h12, h12', h13, h13', h23, hwt⟩
      rw [hk_div] at hwt
      rcases (by omega : v1 = 0 ∨ v1 = 1) with rfl | rfl <;>
        rcases (by omega : v2 = u₂ - 1 ∨ v2 = u₂) with rfl | rfl <;>
        rcases (by omega : v3 = u₃ - 1 ∨ v3 = u₃) with rfl | rfl <;>
        simp only [hq0_div, hq1_div] at hwt <;> try omega
      · exact Or.inl ⟨rfl, by omega⟩
      · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, by omega, by omega⟩)))
    · rintro (⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, _, rfl⟩) <;>
      · simp only [Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        simp only [hk_div, hq0_div, hq1_div]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  ext v; rw [hiff]
  split_ifs with h1 h2 h3 h4 h5 <;> simp only [Finset.mem_singleton, Finset.notMem_empty]
  · exact ⟨by rintro (⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> first | exact h | omega,
      fun hv ↦ Or.inr (Or.inl ⟨hv, h1⟩)⟩
  · exact ⟨by rintro (⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> first | exact h | omega,
      fun hv ↦ Or.inl ⟨hv, h2⟩⟩
  · exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _⟩ | ⟨_, _, _⟩) <;> first | exact h | omega,
      fun hv ↦ Or.inr (Or.inr (Or.inl ⟨hv, h3⟩))⟩
  · exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _⟩ | ⟨_, _, _⟩) <;> first | exact h | omega,
      fun hv ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨hv, h4⟩)))⟩
  · exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨h, _, _⟩) <;> first | exact h | omega,
      fun hv ↦ Or.inr (Or.inr (Or.inr (Or.inr ⟨hv, h5⟩)))⟩
  · exact ⟨by rintro (⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hlt_s, hw_s⟩) <;>
      first | exact False.elim (h5 ⟨hlt_s, hw_s⟩) | omega, False.elim⟩

private lemma tripleInterZeroCount_min_zero {q a b m c₂ c₃ r : ℕ}
    (hc₂ : c₂ ≤ a) (hc₃ : c₃ ≤ b) (hcr : c₂ + c₃ ≤ r)
    (hmin : min (a - c₂) (min (b - c₃) (r - c₂ - c₃)) = 0) :
    Submodule.tripleInterZeroCount q a b m c₂ c₃ r =
      q ^ ((a + b - c₂ - c₃) * (r - c₂ - c₃)) *
        (qBinom q a c₂ * qBinom q b c₃) * qBinom q (m - a - b) (r - c₂ - c₃) := by
  rw [Submodule.tripleInterZeroCount_def, ite_eq_left ⟨hc₂, hc₃, hcr⟩, hmin,
    show Finset.Icc 0 0 = {0} by decide, Finset.sum_singleton]
  simp only [Nat.sub_zero, qBinom_zero_right, one_mul, Finset.range_zero,
    Finset.prod_empty, mul_one]

private lemma qBinom_pred_mul_sub_one_mul_pow {q m a : ℕ} (ha1 : 1 ≤ a) :
    q ^ m * (qBinom q a (a - 1) * (q - 1)) = q ^ (m + a) - q ^ m := by
  rw [qBinom_symm q (by omega : 1 ≤ a), qBinom_one_right_mul_sub_one,
    Nat.mul_sub_left_distrib, mul_one, ← pow_add]

private lemma pow_add_pow_le_pow {q a b m : ℕ} (hq : 2 ≤ q) (hm : 1 ≤ m)
    (ha : a ≤ m - 1) (hb : b ≤ m - 1) : q ^ a + q ^ b ≤ q ^ m := by
  have := Nat.pow_le_pow_right (n := q) (by omega) ha
  have := Nat.pow_le_pow_right (n := q) (by omega) hb
  have : 2 * q ^ (m - 1) ≤ q * q ^ (m - 1) := Nat.mul_le_mul_right _ hq
  have : q * q ^ (m - 1) = q ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
  omega

private lemma mul_tripleInterCount_caseII {q u₂ u₃ k : ℕ} (hq : 2 ≤ q)
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    (q - 1) * Submodule.tripleInterCount q 1 u₂ u₃ k 1 (u₂ - 1) (u₃ - 1) (k - 1) =
      q ^ (k - 1) - q ^ (k - u₂) - q ^ (k - u₃) + q ^ (k + 1 - u₂ - u₃) := by
  rw [Submodule.tripleInterCount_def, ite_eq_left (by omega)]
  dsimp only
  rw [ite_eq_right one_ne_zero, Submodule.tripleInterZeroCount_def, ite_eq_left (by omega),
    show min (u₂ - 1 - (u₂ - 1 - 1))
      (min (u₃ - 1 - (u₃ - 1 - 1)) (k - 1 - 1 - (u₂ - 1 - 1) - (u₃ - 1 - 1))) = 1 by omega,
    show Finset.Icc 0 1 = {0, 1} by decide, Finset.sum_pair (by decide),
    show u₂ - 1 - (u₂ - 1 - 1) = 1 by omega, show u₃ - 1 - (u₃ - 1 - 1) = 1 by omega,
    show k - 1 - (u₂ - 1) - (u₃ - 1) = k + 1 - u₂ - u₃ by omega,
    show k - 1 - 1 - (u₂ - 1 - 1) - (u₃ - 1 - 1) - 0 = k + 2 - u₂ - u₃ by omega,
    show k - 1 - 1 - (u₂ - 1 - 1) - (u₃ - 1 - 1) - 1 = k + 1 - u₂ - u₃ by omega,
    qBinom_eq_zero_of_lt q (by omega : k + 1 - u₂ - u₃ < k + 2 - u₂ - u₃), mul_zero, zero_add,
    show u₂ - 1 + (u₃ - 1) - (u₂ - 1 - 1) - (u₃ - 1 - 1) - 1 = 1 by omega, one_mul,
    show ∏ i ∈ Finset.range 1, (q ^ 1 - q ^ i) = q - 1 by simp,
    qBinom_self, qBinom_self, one_mul, one_mul, mul_one,
    qBinom_symm q (by omega : 1 ≤ u₂ - 1), qBinom_symm q (by omega : 1 ≤ u₃ - 1),
    show (q - 1) * (q ^ (k + 1 - u₂ - u₃) *
        (qBinom q (u₂ - 1) 1 * qBinom q (u₃ - 1) 1 * (q - 1))) =
      q ^ (k + 1 - u₂ - u₃) *
        ((qBinom q (u₂ - 1) 1 * (q - 1)) * (qBinom q (u₃ - 1) 1 * (q - 1))) by ring,
    qBinom_one_right_mul_sub_one, qBinom_one_right_mul_sub_one]
  have ha1 := Nat.one_le_pow (u₂ - 1) q (by omega); have hb1 := Nat.one_le_pow (u₃ - 1) q (by omega)
  have hle1 : q ^ (k - u₂) ≤ q ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hle_sum := pow_add_pow_le_pow hq (by omega : 1 ≤ k - 1) (by omega : k - u₂ ≤ k - 1 - 1)
    (by omega : k - u₃ ≤ k - 1 - 1)
  have hle2 : q ^ (k - u₃) ≤ q ^ (k - 1) - q ^ (k - u₂) := by omega
  have hk1 : q ^ (k - 1) = q ^ (k + 1 - u₂ - u₃) * q ^ (u₂ - 1) * q ^ (u₃ - 1) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hku2 : q ^ (k - u₂) = q ^ (k + 1 - u₂ - u₃) * q ^ (u₃ - 1) := by
    rw [← pow_add]; congr 1; omega
  have hku3 : q ^ (k - u₃) = q ^ (k + 1 - u₂ - u₃) * q ^ (u₂ - 1) := by
    rw [← pow_add]; congr 1; omega
  zify [ha1, hb1, hle1, hle2]
  simp only [← Nat.cast_pow]; rw [hk1, hku2, hku3]; push_cast; ring

private lemma mul_tripleInterCount_one_single {q u₂ u₃ k v₂ v₃ : ℕ}
    (hu₂ : 1 ≤ u₂) (hu₃ : 1 ≤ u₃) (hv₂1 : 1 ≤ v₂) (hv₃1 : 1 ≤ v₃)
    (hv₂u : v₂ ≤ u₂) (hv₃u : v₃ ≤ u₃) (hvr : v₂ + v₃ ≤ k)
    (hmin : min (u₂ - 1 - (v₂ - 1))
      (min (u₃ - 1 - (v₃ - 1)) (k - 1 - 1 - (v₂ - 1) - (v₃ - 1))) = 0) :
    (q - 1) * Submodule.tripleInterCount q 1 u₂ u₃ k 1 v₂ v₃ (k - 1) =
      q ^ ((u₂ + u₃ - v₂ - v₃) * (k - v₂ - v₃)) *
        (qBinom q (u₂ - 1) (v₂ - 1) * qBinom q (u₃ - 1) (v₃ - 1) * (q - 1)) *
        qBinom q (k + 1 - u₂ - u₃) (k - v₂ - v₃) := by
  rw [Submodule.tripleInterCount_def, ite_eq_left (by omega)]; dsimp only
  rw [ite_eq_right one_ne_zero, tripleInterZeroCount_min_zero (by omega) (by omega) (by omega) hmin,
    show u₂ - 1 + (u₃ - 1) - (v₂ - 1) - (v₃ - 1) = u₂ + u₃ - v₂ - v₃ by omega,
    show k - 1 - 1 - (v₂ - 1) - (v₃ - 1) = k - v₂ - v₃ by omega,
    show k - 1 - (u₂ - 1) - (u₃ - 1) = k + 1 - u₂ - u₃ by omega]; ring

private lemma mul_tripleInterCount_other_cases {q u₂ u₃ k : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    (q - 1) * Submodule.tripleInterCount q 1 u₂ u₃ k 0 (u₂ - 1) (u₃ - 1) (k - 1) =
      q ^ k - q ^ (k - 1) ∧
    (q - 1) * Submodule.tripleInterCount q 1 u₂ u₃ k 1 (u₂ - 1) u₃ (k - 1) =
      q ^ (k - u₃) - q ^ (k + 1 - u₂ - u₃) ∧
    (q - 1) * Submodule.tripleInterCount q 1 u₂ u₃ k 1 u₂ (u₃ - 1) (k - 1) =
      q ^ (k - u₂) - q ^ (k + 1 - u₂ - u₃) ∧
    (u₂ + u₃ < k + 1 →
      (q - 1) * Submodule.tripleInterCount q 1 u₂ u₃ k 1 u₂ u₃ (k - 1) =
        q ^ (k + 1 - u₂ - u₃) - 1) := by
  refine ⟨?_, ?_, ?_, fun hlt ↦ ?_⟩
  · rw [Submodule.tripleInterCount_def, ite_eq_left (by omega)]; dsimp only
    rw [ite_eq_left rfl, tripleInterZeroCount_min_zero le_rfl le_rfl (by omega) (by omega),
      show u₂ - 1 + (u₃ - 1) - (u₂ - 1) - (u₃ - 1) = 0 by omega, zero_mul, pow_zero,
      qBinom_self, qBinom_self, qBinom_self, one_mul, mul_one, mul_one, mul_one,
      show q ^ k = q * q ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)],
      Nat.mul_sub_right_distrib, one_mul]
  · rw [mul_tripleInterCount_one_single (by omega) (by omega) (by omega) (by omega)
        (by omega) le_rfl (by omega) (by omega),
      show u₂ + u₃ - (u₂ - 1) - u₃ = 1 by omega, one_mul,
      show k - (u₂ - 1) - u₃ = k + 1 - u₂ - u₃ by omega, qBinom_self, qBinom_self,
      mul_one, mul_one, qBinom_pred_mul_sub_one_mul_pow (by omega : 1 ≤ u₂ - 1),
      show k + 1 - u₂ - u₃ + (u₂ - 1) = k - u₃ by omega]
  · rw [mul_tripleInterCount_one_single (by omega) (by omega) (by omega) (by omega)
        le_rfl (by omega) (by omega) (by omega),
      show u₂ + u₃ - u₂ - (u₃ - 1) = 1 by omega, one_mul,
      show k - u₂ - (u₃ - 1) = k + 1 - u₂ - u₃ by omega, qBinom_self, qBinom_self,
      one_mul, mul_one, qBinom_pred_mul_sub_one_mul_pow (by omega : 1 ≤ u₃ - 1),
      show k + 1 - u₂ - u₃ + (u₃ - 1) = k - u₂ by omega]
  · rw [mul_tripleInterCount_one_single (by omega) (by omega) (by omega) (by omega)
        le_rfl le_rfl (by omega) (by omega),
      show u₂ + u₃ - u₂ - u₃ = 0 by omega, zero_mul, pow_zero, qBinom_self,
      qBinom_self, one_mul, one_mul, one_mul, show k - u₂ - u₃ = k + 1 - u₂ - u₃ - 1 by omega,
      mul_comm (q - 1)]
    simpa using qBinom_pred_mul_sub_one_mul_pow (q := q) (m := 0) (by omega : 1 ≤ k + 1 - u₂ - u₃)

private lemma weightDistribution_mss_all (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u₂ u₃ k w : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    let q := Fintype.card F
    let d := q ^ (k - 1) - q ^ (u₂ - 1) - q ^ (u₃ - 1)
    (modifiedSolomonStifflerCode F u₂ u₃ k :
        Set (ModifiedSolomonStifflerIdx F u₂ u₃ k → F)).weightDistribution w =
      if w = 0 then 1
      else if w = d then q ^ (k - 1) - q ^ (k - u₂) - q ^ (k - u₃) + q ^ (k + 1 - u₂ - u₃)
      else if w = d + 1 then q ^ k - q ^ (k - 1)
      else if w = d + q ^ (u₂ - 1) then q ^ (k - u₂) - q ^ (k + 1 - u₂ - u₃)
      else if w = d + q ^ (u₃ - 1) then q ^ (k - u₃) - q ^ (k + 1 - u₂ - u₃)
      else if u₂ + u₃ < k + 1 ∧ w = d + q ^ (u₂ - 1) + q ^ (u₃ - 1) then
        q ^ (k + 1 - u₂ - u₃) - 1
      else 0 := by
  intro q d; have hq : 2 ≤ q := Fintype.one_lt_card
  by_cases hw0 : w = 0
  · subst hw0
    rw [ite_eq_left rfl,
      Set.weightDistribution_zero (modifiedSolomonStifflerCode F u₂ u₃ k).zero_mem]
  · obtain ⟨hc1, hc3, hc4, hc5⟩ := mul_tripleInterCount_other_cases (q := q) hu₂1 hu₂₃ hu₃k hsum
    rw [ite_eq_right hw0,
      InformationTheory.weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one
        _ (by omega : 1 ≤ w),
      subcodeSupportWeightDist_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum le_rfl
        (by omega : 1 ≤ k), modifiedSolomonStifflerSSWD_def]
    change (q - 1) * ∑ v ∈ modifiedSolomonStifflerZ q u₂ u₃ k 1 w,
        Submodule.tripleInterCount q 1 u₂ u₃ k v.1 v.2.1 v.2.2 (k - 1) = _
    rw [mss_Z_one_eq hq hu₂1 hu₂₃ hu₃k hsum]
    split_ifs with h1 h2 h3 h4 h5 <;> simp only [Finset.sum_singleton, Finset.sum_empty, mul_zero]
    · exact mul_tripleInterCount_caseII hq hu₂1 hu₂₃ hu₃k hsum
    · exact hc1
    · exact hc4
    · exact hc3
    · exact hc5 h5.1

/-- Five-weight Hamming weight distribution of `modifiedSolomonStifflerCode` when
`u₂ + u₃ < k + 1`. -/
theorem weightDistribution_modifiedSolomonStifflerCode_lt
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {u₂ u₃ k w : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ < k + 1) :
    let q := Fintype.card F; let d := q ^ (k - 1) - q ^ (u₂ - 1) - q ^ (u₃ - 1)
    (modifiedSolomonStifflerCode F u₂ u₃ k :
        Set (ModifiedSolomonStifflerIdx F u₂ u₃ k → F)).weightDistribution w =
      if w = 0 then 1
      else if w = d then q ^ (k - 1) - q ^ (k - u₂) - q ^ (k - u₃) + q ^ (k + 1 - u₂ - u₃)
      else if w = d + 1 then q ^ k - q ^ (k - 1)
      else if w = d + q ^ (u₂ - 1) then q ^ (k - u₂) - q ^ (k + 1 - u₂ - u₃)
      else if w = d + q ^ (u₃ - 1) then q ^ (k - u₃) - q ^ (k + 1 - u₂ - u₃)
      else if w = d + q ^ (u₂ - 1) + q ^ (u₃ - 1) then q ^ (k + 1 - u₂ - u₃) - 1
      else 0 := by
  rw [weightDistribution_mss_all F hu₂1 hu₂₃ hu₃k hsum.le]; simp only [hsum, true_and]

/-- Four-weight Hamming weight distribution of `modifiedSolomonStifflerCode` when
`u₂ + u₃ = k + 1` (since `q ^ (k + 1 - u₂ - u₃) = q ^ 0 = 1`). -/
theorem weightDistribution_modifiedSolomonStifflerCode_eq
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {u₂ u₃ k w : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ = k + 1) :
    let q := Fintype.card F; let d := q ^ (k - 1) - q ^ (u₂ - 1) - q ^ (u₃ - 1)
    (modifiedSolomonStifflerCode F u₂ u₃ k :
        Set (ModifiedSolomonStifflerIdx F u₂ u₃ k → F)).weightDistribution w =
      if w = 0 then 1
      else if w = d then q ^ (k - 1) - q ^ (k - u₂) - q ^ (k - u₃) + 1
      else if w = d + 1 then q ^ k - q ^ (k - 1)
      else if w = d + q ^ (u₂ - 1) then q ^ (k - u₂) - 1
      else if w = d + q ^ (u₃ - 1) then q ^ (k - u₃) - 1
      else 0 := by
  rw [weightDistribution_mss_all F hu₂1 hu₂₃ hu₃k hsum.le]
  have hnot : ¬ u₂ + u₃ < k + 1 := by omega
  have hexp : k + 1 - u₂ - u₃ = 0 := by omega
  simp only [hnot, false_and, ↓reduceIte, hexp, pow_zero]

end WeightDistribution

/-! ### $r$-Griesmer, almost Griesmer, distance optimality, and existence (Theorem 4.2(e)) -/

section RGriesmerAndExistence

private lemma rGriesmerBound_mss {q u₂ u₃ k r : ℕ} (hq : 2 ≤ q)
    (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hr1 : 1 ≤ r) (hru₂ : r ≤ u₂) :
    let n := (q ^ k - 1) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - 1) / (q - 1) + 1
    let dr := if r < u₂ then
        (q ^ k - q ^ (k - r) - (q ^ u₂ - q ^ (u₂ - r)) - (q ^ u₃ - q ^ (u₃ - r))) / (q - 1)
      else (q ^ k - q ^ (k - r) - (q ^ u₂ - 1) - (q ^ u₃ - q ^ (u₃ - r))) / (q - 1) + 1
    rGriesmerBound q k r dr = if r < u₂ then n - 1 else n := by
  intro n dr; let I : Finset ℕ := {u₂, u₃}; let δ : ℕ := if r < u₂ then 0 else 1
  have hdy := qAdicTailSplit_ceilDiv_sum (g := fun i ↦ i - r) (δ := δ) hq le_rfl hr1
    (by omega : r ≤ k) I
    (fun a ha b hb hab ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, I] at ha hb
      dsimp only; omega)
    (fun i hi ↦ by simp only [Finset.mem_insert, Finset.mem_singleton, I] at hi; omega)
    (by dsimp only [δ]; split_ifs <;> omega)
    (fun _ ↦ ⟨u₂, Finset.mem_insert_self u₂ _, by by_cases h : r < u₂ <;> simp_all [δ]⟩)
  dsimp only at hdy
  set P : ℕ := ∑ b ∈ Finset.range r, q ^ b
  have hP_mul : (q - 1) * P = q ^ r - 1 := sub_one_mul_sum_range_pow q r
  have hmul_eq : ∀ m : ℕ, r ≤ m → q ^ m - q ^ (m - r) = (q - 1) * (q ^ (m - r) * P) :=
    fun m hm ↦ by
      calc q ^ m - q ^ (m - r)
          = q ^ (m - r) * q ^ r - q ^ (m - r) * 1 := by
            rw [← pow_add, Nat.sub_add_cancel hm, mul_one]
        _ = q ^ (m - r) * (q ^ r - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
        _ = q ^ (m - r) * ((q - 1) * P) := by rw [hP_mul]
        _ = (q - 1) * (q ^ (m - r) * P) := by ring
  have hdiv_eq :
      (q ^ k - q ^ (k - r) - (q ^ u₂ - q ^ (u₂ - r)) - (q ^ u₃ - q ^ (u₃ - r))) / (q - 1) =
        (q ^ (k - r) - (q ^ (u₂ - r) + q ^ (u₃ - r))) * P := by
    have hmul : (q ^ k - q ^ (k - r) - (q ^ u₂ - q ^ (u₂ - r)) - (q ^ u₃ - q ^ (u₃ - r))) =
        (q - 1) * ((q ^ (k - r) - (q ^ (u₂ - r) + q ^ (u₃ - r))) * P) := by
      rw [hmul_eq k (by omega), hmul_eq u₂ hru₂, hmul_eq u₃ (by omega),
        ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib,
        ← Nat.mul_sub_right_distrib, ← Nat.mul_sub_right_distrib, Nat.sub_sub]
    rw [hmul, Nat.mul_div_cancel_left _ (by omega)]
  have hdr_eq : (1 * q ^ (k - r) - ∑ i ∈ I, q ^ (i - r)) * P + δ = dr := by
    rw [one_mul, Finset.sum_pair hu₂₃.ne, ← hdiv_eq]; dsimp only [δ, dr]
    split_ifs with h
    · simp
    · rw [show u₂ - r = 0 by omega, pow_zero]
  rw [rGriesmerBound_def, ← hdr_eq, hdy, one_mul, Finset.sum_pair hu₂₃.ne]
  change (∑ a ∈ Finset.range k, q ^ a) -
      ((∑ a ∈ Finset.range (u₂ - r + r), q ^ a) + (∑ a ∈ Finset.range (u₃ - r + r), q ^ a)) + δ =
    if r < u₂ then n - 1 else n
  rw [show u₂ - r + r = u₂ by omega, show u₃ - r + r = u₃ by omega]
  simp_rw [← pow_sub_one_div_sub_one_eq_sum_range hq]
  have hle_n := pow_div_add_pow_div_le hq (hu₂₃.trans hu₃k) hu₃k
  dsimp only [δ, n]; split_ifs <;> omega

private lemma isRGriesmer_and_optimal_of_isPermutationEquivalent
    {F ι κ : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [Fintype κ]
    {C : LinearCode F ι} {D : LinearCode F κ} (h : IsPermutationEquivalent C D) {r : ℕ}
    (hRG : IsRGriesmerCode C r) (hAG : IsAlmostGriesmerCode C)
    (hopt : IsDistanceOptimalCode C) :
    IsRGriesmerCode D r ∧ IsAlmostGriesmerCode D ∧ IsDistanceOptimalCode D := by
  have hcard : Fintype.card ι = Fintype.card κ := by
    obtain ⟨e, -⟩ := isPermutationEquivalent_iff.mp h; exact Fintype.card_congr e
  have hdef : ∀ s, rGriesmerDefect D s = rGriesmerDefect C s := fun s ↦ by
    rw [rGriesmerDefect_def, rGriesmerDefect_def, hcard, h.finrank_eq,
      generalizedHammingWeight_eq_of_isMonomialEquivalent h.isMonomialEquivalent s]
  rw [isRGriesmerCode_iff] at hRG ⊢; rw [isAlmostGriesmerCode_iff] at hAG ⊢
  refine ⟨⟨hRG.1, h.finrank_eq ▸ hRG.2.1, (hdef r).trans hRG.2.2.1,
      fun j hj1 hjr ↦ (hdef j).symm ▸ hRG.2.2.2 j hj1 hjr⟩,
    ⟨h.finrank_eq ▸ hAG.1, (hdef 1).trans hAG.2⟩,
    InformationTheory.isDistanceOptimalCode_of_isPermutationEquivalent h hopt⟩

/-- For `1 < u₂ < u₃ < k` with `u₂ + u₃ ≤ k + 1`, `modifiedSolomonStifflerCode F u₂ u₃ k` is a
`u₂`-Griesmer code, an almost Griesmer code, and a distance-optimal code. -/
theorem isRGriesmerCode_modifiedSolomonStifflerCode (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] {u₂ u₃ k : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k)
    (hsum : u₂ + u₃ ≤ k + 1) :
    IsRGriesmerCode (modifiedSolomonStifflerCode F u₂ u₃ k) u₂ ∧
      IsAlmostGriesmerCode (modifiedSolomonStifflerCode F u₂ u₃ k) ∧
      IsDistanceOptimalCode (modifiedSolomonStifflerCode F u₂ u₃ k) := by
  let _ : Finite F := Fintype.finite ‹Fintype F›
  let C := modifiedSolomonStifflerCode F u₂ u₃ k
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hdim := finrank_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
  have hcard := card_modifiedSolomonStifflerIdx F (by omega) (by omega) (by omega) hu₃k hsum
  have hle_n := pow_div_add_pow_div_le hq (hu₂₃.trans hu₃k) hu₃k
  have hdef : ∀ r, 1 ≤ r → r ≤ u₂ → rGriesmerDefect C r = if r < u₂ then 1 else 0 := by
    intro r hr1 hru₂
    have hghw := generalizedHammingWeight_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
      hr1 (by omega : r ≤ k)
    have hgb := rGriesmerBound_mss hq hu₂₃ hu₃k hsum hr1 hru₂
    dsimp only at hgb
    rw [rGriesmerDefect_def]; dsimp only [C]
    rw [hcard, hdim]
    by_cases h : r < u₂
    · simp only [h, ↓reduceIte] at hghw hgb ⊢
      rw [hghw, hgb]; omega
    · have hru_eq : r = u₂ := by omega
      subst hru_eq
      simp only [lt_irrefl, ↓reduceIte, hu₂₃] at hghw hgb ⊢
      rw [hghw, hgb]; omega
  have hRG : IsRGriesmerCode C u₂ := (isRGriesmerCode_iff C u₂).mpr ⟨by omega,
    by rw [hdim]; omega, by rw [hdef u₂ (by omega) le_rfl, ite_eq_right (lt_irrefl _)],
    fun j hj1 hju₂ ↦ by rw [hdef j hj1 hju₂.le, ite_eq_left hju₂]; exact one_ne_zero⟩
  have hAG : IsAlmostGriesmerCode C := (isAlmostGriesmerCode_iff C).mpr
    ⟨by rw [hdim]; omega, by rw [hdef 1 le_rfl (by omega), ite_eq_left hu₂1]⟩
  have hdvd : Fintype.card F ∣
      (C : Set (ModifiedSolomonStifflerIdx F u₂ u₃ k → F)).hammingMinDist := by
    set q := Fintype.card F
    rw [hammingMinDist_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum,
      show q ^ (k - 1) = q * q ^ (k - 2) by rw [← pow_succ', show k - 2 + 1 = k - 1 by omega],
      show q ^ (u₂ - 1) = q * q ^ (u₂ - 2) by rw [← pow_succ', show u₂ - 2 + 1 = u₂ - 1 by omega],
      show q ^ (u₃ - 1) = q * q ^ (u₃ - 2) by rw [← pow_succ', show u₃ - 2 + 1 = u₃ - 1 by omega],
      ← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
    exact dvd_mul_right q _
  exact ⟨hRG, hAG, InformationTheory.isDistanceOptimalCode_of_isAlmostGriesmerCode_of_dvd
    hAG (by rw [hdim]; omega) hdvd⟩

/-- Existential `[n, k, d]_q` linear code in `Fin n → F` from the modified Solomon–Stiffler
construction: for `1 < u₂ < u₃ < k` with `u₂ + u₃ ≤ k + 1`, there exists an `[n, k, d]_q`-linear
code on `Fin n` having the dimension, minimum distance, weight distribution, `r`-GHWs, `r`-SSWDs,
`u₂`-Griesmer, almost Griesmer, and distance-optimality properties of
`modifiedSolomonStifflerCode`. -/
theorem exists_modifiedSolomonStifflerCode (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {u₂ u₃ k : ℕ} (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1) :
    let q := Fintype.card F
    let n := (q ^ k - 1) / (q - 1) - (q ^ u₂ - 1) / (q - 1) - (q ^ u₃ - 1) / (q - 1) + 1
    let d := q ^ (k - 1) - q ^ (u₂ - 1) - q ^ (u₃ - 1)
    ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧
      (C : Set (Fin n → F)).hammingMinDist = d ∧
      (∀ w, (C : Set (Fin n → F)).weightDistribution w =
        (modifiedSolomonStifflerCode F u₂ u₃ k :
          Set (ModifiedSolomonStifflerIdx F u₂ u₃ k → F)).weightDistribution w) ∧
      (∀ r, generalizedHammingWeight C r =
        generalizedHammingWeight (modifiedSolomonStifflerCode F u₂ u₃ k) r) ∧
      (∀ r j, subcodeSupportWeightDist C r j =
        subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j) ∧
      IsRGriesmerCode C u₂ ∧ IsAlmostGriesmerCode C ∧ IsDistanceOptimalCode C := by
  intro q n d
  let _ : Finite F := Fintype.finite ‹Fintype F›
  let e : ModifiedSolomonStifflerIdx F u₂ u₃ k ≃ Fin n := Fintype.equivOfCardEq
    ((card_modifiedSolomonStifflerIdx F (by omega) (by omega) (by omega) hu₃k hsum).trans
      (Fintype.card_fin n).symm)
  let C : LinearCode F (Fin n) := (modifiedSolomonStifflerCode F u₂ u₃ k).map
    (LinearEquiv.funCongrLeft F F e.symm :
      (ModifiedSolomonStifflerIdx F u₂ u₃ k → F) →ₗ[F] (Fin n → F))
  have hperm : IsPermutationEquivalent (modifiedSolomonStifflerCode F u₂ u₃ k) C :=
    isPermutationEquivalent_iff.mpr ⟨e, rfl⟩
  obtain ⟨hRG, hAG, hopt⟩ := isRGriesmerCode_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum
  obtain ⟨hRG', hAG', hopt'⟩ :=
    isRGriesmer_and_optimal_of_isPermutationEquivalent hperm hRG hAG hopt
  refine ⟨C,
    hperm.finrank_eq.symm.trans (finrank_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum),
    hperm.hammingMinDist_eq.symm.trans
      (hammingMinDist_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum),
    fun w ↦ ?_,
    fun r ↦
      (generalizedHammingWeight_eq_of_isMonomialEquivalent hperm.isMonomialEquivalent r).symm,
    fun r j ↦ (subcodeSupportWeightDist_eq_of_isMonomialEquivalent
      hperm.isMonomialEquivalent r j).symm, hRG', hAG', hopt'⟩
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · simp
  · rw [weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one C hw,
      weightDistribution_eq_sub_one_mul_subcodeSupportWeightDist_one _ hw,
      subcodeSupportWeightDist_eq_of_isMonomialEquivalent hperm.isMonomialEquivalent 1 w]

end RGriesmerAndExistence

/-! ### Support cardinality bound (Corollary 4.4) and Example 4.5 / Table 3 -/

section Corollary44AndExample45

private lemma card_Icc_mss_le {u r k v₁ : ℕ} (hu1 : 1 ≤ u) (hv₁ : v₁ ≤ 1) :
    (Finset.Icc (max (u - r) v₁) (min (min u (k - r)) (u - 1 + v₁))).card ≤
      min u (min (r + 1) (k - r + 1)) := by
  rw [Nat.card_Icc]; omega

/-- Support cardinality upper bound for `modifiedSolomonStifflerCode`: for every `1 ≤ r ≤ k`, the
number of weights `0 ≤ j ≤ n` with `A_j^r(C) ≠ 0` is at most
`2 * min (u₂ * u₃) (min ((r + 1) ^ 2) ((k - r + 1) ^ 2))`. -/
theorem card_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le
    (F : Type*) [Field F] [Finite F] {u₂ u₃ k r : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ((Finset.range (Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) + 1)).filter
      fun j ↦ subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j ≠ 0).card ≤
      2 * min (u₂ * u₃) (min ((r + 1) ^ 2) ((k - r + 1) ^ 2)) := by
  cases nonempty_fintype F
  set q := Fintype.card F
  let C := modifiedSolomonStifflerCode F u₂ u₃ k
  let A : ℕ → Finset ℕ := fun v₁ ↦
    Finset.Icc (max (u₂ - r) v₁) (min (min u₂ (k - r)) (u₂ - 1 + v₁))
  let B : ℕ → Finset ℕ := fun v₁ ↦
    Finset.Icc (max (u₃ - r) v₁) (min (min u₃ (k - r)) (u₃ - 1 + v₁))
  let V : Finset (ℕ × ℕ × ℕ) := ({0} ×ˢ A 0 ×ˢ B 0) ∪ ({1} ×ˢ A 1 ×ˢ B 1)
  let f : ℕ × ℕ × ℕ → ℕ := fun v ↦
    (q ^ k - q ^ (k - r)) / (q - 1) + (q ^ v.2.1 - 1) / (q - 1) + (q ^ v.2.2 - 1) / (q - 1) + 1 -
      ((q ^ u₂ - 1) / (q - 1) + (q ^ u₃ - 1) / (q - 1) + (q ^ v.1 - 1) / (q - 1))
  have hsub : (Finset.range (Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) + 1)).filter
      (fun j ↦ subcodeSupportWeightDist C r j ≠ 0) ⊆ V.image f := by
    intro j hj
    have hne0 : subcodeSupportWeightDist C r j ≠ 0 := (Finset.mem_filter.mp hj).2
    rw [subcodeSupportWeightDist_modifiedSolomonStifflerCode F hu₂1 hu₂₃ hu₃k hsum hr1 hrk,
      modifiedSolomonStifflerSSWD_def] at hne0
    have hneZ : (modifiedSolomonStifflerZ q u₂ u₃ k r j).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sum_empty] at hne0
      exact hne0 rfl
    obtain ⟨v, hv⟩ := hneZ
    obtain ⟨hv1, hv1', hv2, hv2', hv3, hv3', h12, h12', h13, h13', _, hwt⟩ :=
      (mem_modifiedSolomonStifflerZ q u₂ u₃ k r j v).mp hv
    have hA : v.2.1 ∈ A v.1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hB : v.2.2 ∈ B v.1 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hvV : v ∈ V := by
      rcases v with ⟨v₁, v₂, v₃⟩
      dsimp only at hv1 hv1' hA hB
      rcases (by omega : v₁ = 0 ∨ v₁ = 1) with rfl | rfl
      · exact Finset.mem_union_left _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 0, Finset.mem_product.mpr ⟨hA, hB⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_product.mpr ⟨Finset.mem_singleton_self 1, Finset.mem_product.mpr ⟨hA, hB⟩⟩)
    exact Finset.mem_image.mpr ⟨v, hvV, by dsimp only [f]; omega⟩
  let M := min (u₂ * u₃) (min ((r + 1) ^ 2) ((k - r + 1) ^ 2))
  have hprod_le : ∀ v₁ ≤ 1, (A v₁).card * (B v₁).card ≤ M := fun v₁ hv₁ ↦ by
    have hA_le := card_Icc_mss_le (u := u₂) (r := r) (k := k) (by omega) hv₁
    have hB_le := card_Icc_mss_le (u := u₃) (r := r) (k := k) (by omega) hv₁
    refine le_min (Nat.mul_le_mul (hA_le.trans (min_le_left _ _))
      (hB_le.trans (min_le_left _ _))) (le_min ?_ ?_)
    · rw [sq]; exact Nat.mul_le_mul (hA_le.trans (le_trans (min_le_right _ _) (min_le_left _ _)))
        (hB_le.trans (le_trans (min_le_right _ _) (min_le_left _ _)))
    · rw [sq]; exact Nat.mul_le_mul (hA_le.trans (le_trans (min_le_right _ _) (min_le_right _ _)))
        (hB_le.trans (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hV_le : V.card ≤ 2 * M := by
    calc V.card ≤ ({0} ×ˢ A 0 ×ˢ B 0).card + ({1} ×ˢ A 1 ×ˢ B 1).card := Finset.card_union_le _ _
      _ = (A 0).card * (B 0).card + (A 1).card * (B 1).card := by
          simp only [Finset.card_product, Finset.card_singleton, one_mul]
      _ ≤ M + M := Nat.add_le_add (hprod_le 0 (by omega)) (hprod_le 1 le_rfl)
      _ = 2 * M := by ring
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans hV_le)

/-- Set-cardinality support bound for `modifiedSolomonStifflerCode`:
`{j : ℕ | subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j ≠ 0}.ncard ≤
2 * min (u₂ * u₃) (min ((r + 1) ^ 2) ((k - r + 1) ^ 2))`. -/
theorem ncard_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le
    (F : Type*) [Field F] [Finite F] {u₂ u₃ k r : ℕ}
    (hu₂1 : 1 < u₂) (hu₂₃ : u₂ < u₃) (hu₃k : u₃ < k) (hsum : u₂ + u₃ ≤ k + 1)
    (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    {j : ℕ | subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j ≠ 0}.ncard ≤
      2 * min (u₂ * u₃) (min ((r + 1) ^ 2) ((k - r + 1) ^ 2)) := by
  let S := (Finset.range (Fintype.card (ModifiedSolomonStifflerIdx F u₂ u₃ k) + 1)).filter
    fun j ↦ subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j ≠ 0
  have heq : {j : ℕ | subcodeSupportWeightDist (modifiedSolomonStifflerCode F u₂ u₃ k) r j ≠ 0} =
      (S : Set ℕ) := by
    ext j; simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun hj ↦ ⟨by by_contra hlt; exact hj (subcodeSupportWeightDist_eq_zero_of_card_lt _
      (by omega)), hj⟩, fun h ↦ h.2⟩
  rw [heq, Set.ncard_coe_finset]
  exact card_support_subcodeSupportWeightDist_modifiedSolomonStifflerCode_le
    F hu₂1 hu₂₃ hu₃k hsum hr1 hrk

/-- Binary column integers in `{1, ..., 31}` for the `[22, 5, 10]_2` binary code `C₁`. -/
def example45Cols1 : Fin 22 → ℕ :=
  ![4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31]

/-- Defining equation for `example45Cols1`. -/
theorem example45Cols1_def :
    example45Cols1 =
      ![4, 5, 6, 7, 10, 11, 12, 13, 14, 15, 18, 19, 20, 21, 22, 23, 26, 27, 28, 29, 30, 31] :=
  rfl

/-- Binary column integers in `{1, ..., 31}` for the `[14, 5, 6]_2` binary code `C₂`. -/
def example45Cols2 : Fin 14 → ℕ :=
  ![6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31]

/-- Defining equation for `example45Cols2`. -/
theorem example45Cols2_def :
    example45Cols2 = ![6, 7, 10, 11, 14, 15, 18, 19, 22, 23, 26, 27, 30, 31] := rfl

/-- Binary `5 × n` matrix over `ZMod 2` whose `j`-th column encodes the `5`-bit expansion of
`cols j`. -/
def example45BitMatrix {n : ℕ} (cols : Fin n → ℕ) : Matrix (Fin 5) (Fin n) (ZMod 2) :=
  fun i j ↦ if (cols j / 2 ^ i.1) % 2 = 1 then 1 else 0

/-- Defining equation for `example45BitMatrix`. -/
theorem example45BitMatrix_def {n : ℕ} (cols : Fin n → ℕ) :
    example45BitMatrix cols = fun i j ↦ if (cols j / 2 ^ i.1) % 2 = 1 then 1 else 0 := rfl

/-- Generator matrix `[S_{2,5} \ [G_2, G_3 \ G_1]]` of the `[22, 5, 10]_2` binary code `C₁`. -/
def example45Gen1 : Matrix (Fin 5) (Fin 22) (ZMod 2) := example45BitMatrix example45Cols1

/-- Defining equation for `example45Gen1`. -/
theorem example45Gen1_def : example45Gen1 = example45BitMatrix example45Cols1 := rfl

/-- Explicit `[22, 5, 10]_2` binary code `C₁` generated by `example45Gen1`. -/
def example45C1 : LinearCode (ZMod 2) (Fin 22) := example45Gen1.generatedBy

/-- Defining equation for `example45C1`. -/
theorem example45C1_def : example45C1 = example45Gen1.generatedBy := rfl

/-- Generator matrix `[S_{2,5} \ [G_2, G_4 \ G_1]]` of the `[14, 5, 6]_2` binary code `C₂`. -/
def example45Gen2 : Matrix (Fin 5) (Fin 14) (ZMod 2) := example45BitMatrix example45Cols2

/-- Defining equation for `example45Gen2`. -/
theorem example45Gen2_def : example45Gen2 = example45BitMatrix example45Cols2 := rfl

/-- Explicit `[14, 5, 6]_2` binary code `C₂` generated by `example45Gen2`. -/
def example45C2 : LinearCode (ZMod 2) (Fin 14) := example45Gen2.generatedBy

/-- Defining equation for `example45C2`. -/
theorem example45C2_def : example45C2 = example45Gen2.generatedBy := rfl

private lemma projectivization_mk_rep_zmod_two {V : Type*} [AddCommGroup V]
    [Module (ZMod 2) V] (v : V) (hv : v ≠ 0) :
    (Projectivization.mk (ZMod 2) v hv).rep = v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep (ZMod 2) v hv
  have ha1 : (a : ZMod 2) = 1 := by
    have hlt := ZMod.val_lt (a : ZMod 2)
    have h0 : (a : ZMod 2).val ≠ 0 := fun h ↦
      Units.ne_zero a (by rw [← ZMod.natCast_zmod_val (a : ZMod 2), h, Nat.cast_zero])
    rw [← ZMod.natCast_zmod_val (a : ZMod 2), show (a : ZMod 2).val = 1 by omega, Nat.cast_one]
  rw [← ha, Units.smul_def, ha1, one_smul]

private lemma isPermutationEquivalent_mss_ex45 {u₃ n : ℕ} (hu₃1 : 1 < u₃) (hu₃5 : u₃ < 5)
    (hsum : 2 + u₃ ≤ 6) (cols : Fin n → ℕ)
    (hn : (2 ^ 5 - 1) / (2 - 1) - (2 ^ 2 - 1) / (2 - 1) - (2 ^ u₃ - 1) / (2 - 1) + 1 = n)
    (hcol_inj : ∀ j₁ j₂ : Fin n,
      (∀ i : Fin 5, (cols j₁ / 2 ^ i.1) % 2 = (cols j₂ / 2 ^ i.1) % 2) → j₁ = j₂)
    (hne_bit : ∀ j : Fin n, ∃ i : Fin 5, (cols j / 2 ^ i.1) % 2 = 1)
    (hnot2_bit : ∀ j : Fin n, ∃ i : Fin 5, 2 ≤ i.1 ∧ (cols j / 2 ^ i.1) % 2 = 1)
    (hnot3_bit : ∀ j : Fin n, ∃ i : Fin 5,
      i.1 ≠ 0 ∧ i.1 < 5 + 1 - u₃ ∧ (cols j / 2 ^ i.1) % 2 = 1) :
    IsPermutationEquivalent (modifiedSolomonStifflerCode (ZMod 2) 2 u₃ 5)
      (example45BitMatrix cols).generatedBy := by
  let G := example45BitMatrix cols; have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hcol_one : ∀ (i : Fin 5) (j : Fin n), (cols j / 2 ^ i.1) % 2 = 1 → G.col j i = 1 :=
    fun i j hbit ↦ by
      rw [Matrix.col_apply]; dsimp only [G, example45BitMatrix]; rw [ite_eq_left hbit]
  have hne : ∀ j : Fin n, G.col j ≠ 0 := fun j h0 ↦ by
    obtain ⟨i, hi⟩ := hne_bit j; exact h10 ((hcol_one i j hi).symm.trans (congrFun h0 i))
  have hnotin2 : ∀ j : Fin n, G.col j ∉ mssSubspace2 (ZMod 2) 2 5 := fun j hm ↦ by
    obtain ⟨i, hi2, hb⟩ := hnot2_bit j
    exact h10 ((hcol_one i j hb).symm.trans ((mem_mssSubspace2.mp hm) i hi2))
  have hnotin3 : ∀ j : Fin n, G.col j ∉ mssSubspace3 (ZMod 2) u₃ 5 := fun j hm ↦ by
    obtain ⟨i, hi0, hiu, hb⟩ := hnot3_bit j
    exact h10 ((hcol_one i j hb).symm.trans ((mem_mssSubspace3.mp hm) i hi0 hiu))
  have hinj : Function.Injective G.col := fun j₁ j₂ h ↦
    hcol_inj j₁ j₂ fun i ↦ by
      have hi := congrFun h i; simp only [Matrix.col_apply, G, example45BitMatrix] at hi
      split_ifs at hi <;> simp_all
  let f : Fin n → ModifiedSolomonStifflerIdx (ZMod 2) 2 u₃ 5 := fun j ↦
    ⟨Projectivization.mk (ZMod 2) (G.col j) (hne j),
      by rw [projectivization_mk_rep_zmod_two]; exact hnotin2 j,
      by rw [projectivization_mk_rep_zmod_two]; exact hnotin3 j⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ hj ↦ by
    have hrep := congrArg (fun p : ModifiedSolomonStifflerIdx (ZMod 2) 2 u₃ 5 ↦ p.1.rep) hj
    dsimp only [f] at hrep
    rw [projectivization_mk_rep_zmod_two, projectivization_mk_rep_zmod_two] at hrep
    exact hinj hrep
  have hcard_mss := card_modifiedSolomonStifflerIdx (ZMod 2) (by decide) (by decide)
    (by omega) hu₃5 hsum
  rw [ZMod.card] at hcard_mss
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_fin, hcard_mss, hn]⟩)
  have heq : (modifiedSolomonStifflerGen (ZMod 2) 2 u₃ 5).submatrix id e = G := by
    ext i j; rw [Matrix.submatrix_apply, id_eq, modifiedSolomonStifflerGen_apply]
    change (f j).1.rep i = G i j; rw [projectivization_mk_rep_zmod_two]; rfl
  refine isPermutationEquivalent_iff.mpr ⟨e.symm, ?_⟩
  rw [Equiv.symm_symm, modifiedSolomonStifflerCode_def, ← Matrix.generatedBy_submatrix_equiv, heq]

private abbrev ex45RowSpec (u₃ n r : ℕ) (S : Finset (ℕ × ℕ)) : Prop :=
  (S.image Prod.fst).card = S.card ∧ (∀ p ∈ S, p.1 ≤ n) ∧
  (∀ j ∈ Finset.range (n + 1), j ∉ S.image Prod.fst →
    modifiedSolomonStifflerZ 2 2 u₃ 5 r j = ∅) ∧
  (∀ p ∈ S, modifiedSolomonStifflerSSWD 2 2 u₃ 5 r p.1 = p.2)

private lemma example45_table3_aux {u₃ n r : ℕ} (hu₃2 : 2 < u₃) (hu₃5 : u₃ < 5)
    (hsum : 2 + u₃ ≤ 6) (hr1 : 1 ≤ r) (hr5 : r ≤ 5) {C : LinearCode (ZMod 2) (Fin n)}
    (hperm : IsPermutationEquivalent (modifiedSolomonStifflerCode (ZMod 2) 2 u₃ 5) C)
    {S : Finset (ℕ × ℕ)} (hspec : ex45RowSpec u₃ n r S) (j : ℕ) :
    subcodeSupportWeightDist C r j = ∑ p ∈ S, if j = p.1 then p.2 else 0 := by
  obtain ⟨huniq, hbound, hzero, hvals⟩ := hspec
  by_cases hj_le : j ≤ n
  · rw [← subcodeSupportWeightDist_eq_of_isMonomialEquivalent hperm.isMonomialEquivalent r j,
      subcodeSupportWeightDist_modifiedSolomonStifflerCode (ZMod 2) (by decide) hu₃2 hu₃5
        hsum hr1 hr5, ZMod.card]
    by_cases hmem : ∃ p ∈ S, j = p.1
    · obtain ⟨p₀, hp₀, rfl⟩ := hmem
      have hinj := Finset.injOn_of_card_image_eq huniq
      rw [hvals p₀ hp₀, Finset.sum_eq_single p₀
        (fun p hp hne ↦ ite_eq_right fun hpeq : p₀.1 = p.1 ↦
          hne (hinj (Finset.mem_coe.mpr hp) (Finset.mem_coe.mpr hp₀) hpeq.symm))
        (fun hnot ↦ absurd hp₀ hnot), ite_eq_left rfl]
    · have hnot_img : j ∉ S.image Prod.fst := by
        rw [Finset.mem_image]; rintro ⟨p, hp, rfl⟩; exact hmem ⟨p, hp, rfl⟩
      rw [modifiedSolomonStifflerSSWD_def, hzero j (Finset.mem_range.mpr (by omega)) hnot_img,
        Finset.sum_empty,
        Finset.sum_eq_zero fun p hp ↦ ite_eq_right fun hjp ↦ hmem ⟨p, hp, hjp⟩]
  · rw [subcodeSupportWeightDist_eq_zero_of_card_lt C (by rw [Fintype.card_fin]; omega),
      Finset.sum_eq_zero fun p hp ↦ ite_eq_right (by have := hbound p hp; omega)]

private lemma example45_params_and_table3 {u₃ n d : ℕ} (hu₃2 : 2 < u₃) (hu₃5 : u₃ < 5)
    (hsum : 2 + u₃ ≤ 6) {C : LinearCode (ZMod 2) (Fin n)}
    (hperm : IsPermutationEquivalent (modifiedSolomonStifflerCode (ZMod 2) 2 u₃ 5) C)
    (hd_eq : 2 ^ 4 - 2 ^ 1 - 2 ^ (u₃ - 1) = d) (S1 S2 S3 S4 : Finset (ℕ × ℕ))
    (hc1 : ex45RowSpec u₃ n 1 S1) (hc2 : ex45RowSpec u₃ n 2 S2)
    (hc3 : ex45RowSpec u₃ n 3 S3) (hc4 : ex45RowSpec u₃ n 4 S4) :
    Module.finrank (ZMod 2) C = 5 ∧ (C : Set (Fin n → ZMod 2)).hammingMinDist = d ∧
    IsRGriesmerCode C 2 ∧ IsAlmostGriesmerCode C ∧ IsDistanceOptimalCode C ∧
    (∀ j, subcodeSupportWeightDist C 1 j = ∑ p ∈ S1, if j = p.1 then p.2 else 0) ∧
    (∀ j, subcodeSupportWeightDist C 2 j = ∑ p ∈ S2, if j = p.1 then p.2 else 0) ∧
    (∀ j, subcodeSupportWeightDist C 3 j = ∑ p ∈ S3, if j = p.1 then p.2 else 0) ∧
    (∀ j, subcodeSupportWeightDist C 4 j = ∑ p ∈ S4, if j = p.1 then p.2 else 0) := by
  obtain ⟨hRG, hAG, hopt⟩ :=
    isRGriesmerCode_modifiedSolomonStifflerCode (ZMod 2) (by decide) (by omega) hu₃5 hsum
  obtain ⟨hRG', hAG', hopt'⟩ :=
    isRGriesmer_and_optimal_of_isPermutationEquivalent hperm hRG hAG hopt
  have aux := fun {r S} (hr1 : 1 ≤ r) (hr5 : r ≤ 5) (hc : ex45RowSpec u₃ n r S) ↦
    example45_table3_aux hu₃2 hu₃5 hsum hr1 hr5 hperm hc
  exact ⟨hperm.finrank_eq.symm.trans
      (finrank_modifiedSolomonStifflerCode (ZMod 2) (by decide) (by omega) hu₃5 hsum),
    by rw [← hperm.hammingMinDist_eq,
        hammingMinDist_modifiedSolomonStifflerCode (ZMod 2) (by decide) (by omega) hu₃5 hsum,
        ZMod.card]; exact hd_eq,
    hRG', hAG', hopt', aux (by decide) (by decide) hc1, aux (by decide) (by decide) hc2,
    aux (by decide) (by decide) hc3, aux (by decide) (by decide) hc4⟩

/-- Parameters, optimality, and complete `1`-, `2`-, `3`-, and `4`-SSWDs of the `[22, 5, 10]_2`
`2`-Griesmer, almost Griesmer, distance-optimal code `example45C1`. -/
theorem example45_C1_parameters_and_table3 :
    Module.finrank (ZMod 2) example45C1 = 5 ∧
    (example45C1 : Set (Fin 22 → ZMod 2)).hammingMinDist = 10 ∧
    IsRGriesmerCode example45C1 2 ∧ IsAlmostGriesmerCode example45C1 ∧
    IsDistanceOptimalCode example45C1 ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C1 1 j =
      ∑ p ∈ ({(10, 6), (11, 16), (12, 6), (14, 2), (16, 1)} : Finset (ℕ × ℕ)),
        if j = p.1 then p.2 else 0) ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C1 2 j =
      ∑ p ∈ ({(16, 60), (17, 48), (18, 35), (19, 8), (20, 3), (22, 1)} : Finset (ℕ × ℕ)),
        if j = p.1 then p.2 else 0) ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C1 3 j =
      ∑ p ∈ ({(19, 48), (20, 87), (21, 12), (22, 8)} : Finset (ℕ × ℕ)),
        if j = p.1 then p.2 else 0) ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C1 4 j =
      ∑ p ∈ ({(21, 22), (22, 9)} : Finset (ℕ × ℕ)), if j = p.1 then p.2 else 0) := by
  rw [example45C1_def, example45Gen1_def]
  exact example45_params_and_table3 (u₃ := 3) (by decide) (by decide) (by decide)
    (isPermutationEquivalent_mss_ex45 (u₃ := 3) (by decide) (by decide) (by decide)
      example45Cols1 (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- Parameters, optimality, and complete `1`-, `2`-, `3`-, and `4`-SSWDs of the `[14, 5, 6]_2`
`2`-Griesmer, almost Griesmer, distance-optimal code `example45C2` (with `A_6^1(C₂) = 7`). -/
theorem example45_C2_parameters_and_table3 :
    Module.finrank (ZMod 2) example45C2 = 5 ∧
    (example45C2 : Set (Fin 14 → ZMod 2)).hammingMinDist = 6 ∧
    IsRGriesmerCode example45C2 2 ∧ IsAlmostGriesmerCode example45C2 ∧
    IsDistanceOptimalCode example45C2 ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C2 1 j =
      ∑ p ∈ ({(6, 7), (7, 16), (8, 7), (14, 1)} : Finset (ℕ × ℕ)),
        if j = p.1 then p.2 else 0) ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C2 2 j =
      ∑ p ∈ ({(10, 77), (11, 56), (12, 7), (14, 15)} : Finset (ℕ × ℕ)),
        if j = p.1 then p.2 else 0) ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C2 3 j =
      ∑ p ∈ ({(12, 91), (13, 28), (14, 36)} : Finset (ℕ × ℕ)), if j = p.1 then p.2 else 0) ∧
    (∀ j : ℕ, subcodeSupportWeightDist example45C2 4 j =
      ∑ p ∈ ({(13, 14), (14, 17)} : Finset (ℕ × ℕ)), if j = p.1 then p.2 else 0) := by
  rw [example45C2_def, example45Gen2_def]
  exact example45_params_and_table3 (u₃ := 4) (by decide) (by decide) (by decide)
    (isPermutationEquivalent_mss_ex45 (u₃ := 4) (by decide) (by decide) (by decide)
      example45Cols2 (by decide) (by decide) (by decide) (by decide) (by decide))
    (by decide) _ _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- Witness for `example45C2`: `subcodeSupportWeightDist example45C2 1 6 = 7` and is not `6`. -/
theorem example45_C2_sswd_one_six_erratum :
    subcodeSupportWeightDist example45C2 1 6 = 7 ∧
      subcodeSupportWeightDist example45C2 1 6 ≠ 6 := by
  have h1 := example45_C2_parameters_and_table3.2.2.2.2.2.1 6
  have hval : (∑ p ∈ ({(6, 7), (7, 16), (8, 7), (14, 1)} : Finset (ℕ × ℕ)),
      if (6 : ℕ) = p.1 then p.2 else 0) = 7 := by decide
  rw [hval] at h1; exact ⟨h1, by omega⟩

end Corollary44AndExample45

end Papers.arxiv_2408_10005
