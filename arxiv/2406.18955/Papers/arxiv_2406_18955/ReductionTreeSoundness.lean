module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18955.ReductionTree

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Soundness of Multivariate Reduction Trees

This module proves the unconditional soundness theorem `reductionTree_sound` for valid
`ReductionTree` derivations over an injective character `χ`, verifying that `rem*`/`srem*`
partial-fraction steps (`reduceStepZero`, `reduceStepBranch`), Xin–Zhang key transformations
(`keyStep`), and base rational-function leaves (`leafBase`) preserve `CTState.generalCT χ`.

## Main declarations

- `Papers.arxiv_2406_18955.reductionTree_sound`: for any character `χ` injective at `0`
  (`zPowG χ v = 1 → v = 0`) and any `t.Valid χ st`, `t.evalLeaves χ = st.generalCT χ`.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 5 (`Concluding Remark`, soundness of `f^h(\ci s; a_1, ..., a_k)`):
    `reductionTree_sound`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped RatFunc

namespace Papers.arxiv_2406_18955

section ModularHelpers

private lemma list_map_prod {α M : Type*} [CommMonoid M] (L : List α) (f : α → M) :
    (L.map f).prod = ∏ k : Fin L.length, f L[k] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun k : Fin (xs.length + 1) ↦ f (x :: xs)[k]).symm

private lemma list_map_prod_inv {α G : Type*} [CommGroupWithZero G] (L : List α) (f : α → G) :
    (L.map fun x ↦ (f x)⁻¹).prod = (L.map f).prod⁻¹ := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, mul_inv, mul_comm]

private lemma natDegree_list_sum_le {K : Type*} [Semiring K] (L : List K[X]) (N : ℕ)
    (h : ∀ p ∈ L, p.natDegree ≤ N) : L.sum.natDegree ≤ N := by
  induction L with
  | nil => simp
  | cons p ps ih =>
    rw [List.sum_cons]
    exact (natDegree_add_le p ps.sum).trans
      (max_le (h p (by simp)) (ih fun q hq ↦ h q (by simp [hq])))

private lemma one_sub_C_mul_X_pow_dvd_X_pow_sub {K : Type*} [Field K] {a : ℕ}
    {w : K} (hw : w ≠ 0) {A B : ℕ} {ℓ : ℤ} (hAB : (A : ℤ) = ℓ * (a : ℤ) + (B : ℤ)) :
    (1 - C w * X ^ a) ∣ (X ^ A - C (w ^ (-ℓ)) * X ^ B) := by
  by_cases hℓ : 0 ≤ ℓ
  · let k := ℓ.toNat
    have hk : (k : ℤ) = ℓ := Int.toNat_of_nonneg hℓ
    have hA : A = k * a + B := by zify; rw [hk]; exact hAB
    have hg := mul_neg_geom_sum (C w * X ^ a) k
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm a k] at hg
    have hC : C (w ^ (-ℓ)) * C (w ^ k) = 1 := by
      rw [← map_mul, ← zpow_natCast, hk, ← zpow_add₀ hw, neg_add_cancel, zpow_zero, map_one]
    refine ⟨-C (w ^ (-ℓ)) * X ^ B * ∑ i ∈ Finset.range k, (C w * X ^ a) ^ i, ?_⟩
    calc X ^ A - C (w ^ (-ℓ)) * X ^ B
        = -C (w ^ (-ℓ)) * X ^ B * (1 - C (w ^ k) * X ^ (k * a)) := by
          rw [hA, pow_add]; linear_combination -(X ^ (k * a) * X ^ B) * hC
      _ = _ := by rw [← hg]; ring
  · push Not at hℓ
    let k := (-ℓ).toNat
    have hk : (k : ℤ) = -ℓ := by omega
    have hB : B = k * a + A := by zify; rw [hk]; linarith
    have hg := mul_neg_geom_sum (C w * X ^ a) k
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm a k] at hg
    refine ⟨X ^ A * ∑ i ∈ Finset.range k, (C w * X ^ a) ^ i, ?_⟩
    rw [show X ^ A - C (w ^ (-ℓ)) * X ^ B = X ^ A * (1 - C (w ^ k) * X ^ (k * a)) by
      rw [hB, pow_add, show w ^ (-ℓ) = w ^ k by rw [← zpow_natCast, hk]]; ring, ← hg]
    ring

private lemma dvd_prod_sub_prod {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (D : R) (f g : ι → R) (h : ∀ i ∈ s, D ∣ f i - g i) : D ∣ (∏ i ∈ s, f i) - (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, show f i * ∏ j ∈ s, f j - g i * ∏ j ∈ s, g j =
      (f i - g i) * ∏ j ∈ s, f j + g i * (∏ j ∈ s, f j - ∏ j ∈ s, g j) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (h i (Finset.mem_insert_self i s)) _)
      (dvd_mul_of_dvd_right (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) _)

private lemma underlinedConstTerm_congr_mod {K : Type*} [Field K] {a : ℕ} (ha : 0 < a)
    {w : K} (hw : w ≠ 0) {F G : K⟮X⟯} {U₁ V₁ U₂ V₂ : K[X]} (hV₁ : V₁ ≠ 0) (hV₂ : V₂ ≠ 0)
    (hF : F = algebraMap K[X] K⟮X⟯ U₁ / algebraMap K[X] K⟮X⟯ V₁)
    (hG : G = algebraMap K[X] K⟮X⟯ U₂ / algebraMap K[X] K⟮X⟯ V₂)
    (hcop₁ : IsCoprime V₁ (1 - C w * X ^ a)) (hcop₂ : IsCoprime V₂ (1 - C w * X ^ a))
    (hdvd : (1 - C w * X ^ a) ∣ U₁ * V₂ - U₂ * V₁) :
    RatFunc.underlinedConstTerm a w F = RatFunc.underlinedConstTerm a w G :=
  RatFunc.underlinedConstTerm_eq_of_sub_dvd ha hw (mul_ne_zero hV₁ hV₂)
    (by rw [hF, map_mul, map_mul, mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hV₂)])
    (by rw [hG, map_mul, map_mul, mul_comm (algebraMap K[X] K⟮X⟯ V₁),
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hV₁)]) (IsCoprime.mul_left hcop₁ hcop₂) hdvd

end ModularHelpers

section SoundnessHelpers

private def minNegExp {K : Type*} {d : ℕ} (L : List (ℤ × (Fin d → ℚ) × K)) : ℕ :=
  L.foldr (fun p acc ↦ max (-p.1).toNat acc) 0

private lemma le_minNegExp {K : Type*} {d : ℕ} {L : List (ℤ × (Fin d → ℚ) × K)}
    {p : ℤ × (Fin d → ℚ) × K} (hp : p ∈ L) : (-p.1).toNat ≤ minNegExp L := by
  induction L with
  | nil => cases hp
  | cons _ _ ih => rcases List.mem_cons.mp hp with rfl | h <;>
      [exact le_max_left _ _; exact (ih h).trans (le_max_right _ _)]

variable {K : Type*} [Field K] {d : ℕ}

private noncomputable def clearedNumPoly (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (S : ℕ)
    (L : List (ℤ × (Fin d → ℚ) × K)) : K[X] :=
  (L.map fun p ↦ C (p.2.2 * zPowG χ p.2.1) * X ^ (p.1 + (S : ℤ)).toNat).sum

private lemma numRatFunc_eq_div (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (S : ℕ)
    (L : List (ℤ × (Fin d → ℚ) × K)) (hS : ∀ p ∈ L, (-p.1).toNat ≤ S) :
    (L.map fun p ↦ RatFunc.C (p.2.2 * zPowG χ p.2.1) * (RatFunc.X : K⟮X⟯) ^ p.1).sum =
      algebraMap K[X] K⟮X⟯ (clearedNumPoly χ S L) / algebraMap K[X] K⟮X⟯ (X ^ S) := by
  rw [eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero S X_ne_zero))]
  induction L with
  | nil => simp [clearedNumPoly]
  | cons p ps ih =>
    have hp := hS p List.mem_cons_self
    have hXp : (RatFunc.X : K⟮X⟯) ^ p.1 * (RatFunc.X : K⟮X⟯) ^ S =
        (RatFunc.X : K⟮X⟯) ^ (p.1 + (S : ℤ)).toNat := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero,
        show ((p.1 + (S : ℤ)).toNat : ℤ) = p.1 + (S : ℤ) by omega]
    simp only [List.map_cons, List.sum_cons, clearedNumPoly, map_add, map_mul, map_pow,
      RatFunc.algebraMap_C, RatFunc.algebraMap_X] at ih ⊢
    rw [add_mul, ih fun q hq ↦ hS q (List.mem_cons_of_mem _ hq), mul_assoc, hXp]

private lemma linearIndependent_pair_smul_ne_zero {m : ℕ} {exp : Fin m → (Fin d → ℚ)}
    (hlin : LinearIndependent ℚ exp) {i j : Fin m} (hij : i ≠ j) {a : ℚ} (ha : a ≠ 0) (b : ℚ) :
    a • exp i + b • exp j ≠ 0 := by
  classical
  intro hv0
  rw [Fintype.linearIndependent_iff] at hlin
  let c : Fin m → ℚ := fun k ↦ if k = i then a else if k = j then b else 0
  have hci := hlin c (by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩), Finset.sum_eq_zero fun k hk ↦ by
        simp [c, (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1, (Finset.mem_erase.mp hk).1],
      add_zero]
    simpa [c, hij.symm] using hv0) i
  simp only [c, ↓reduceIte] at hci
  exact ha hci

private lemma isCoprime_denom_of_eq_div {F : K⟮X⟯} {U V D : K[X]}
    (hF : F = algebraMap K[X] K⟮X⟯ U / algebraMap K[X] K⟮X⟯ V) (hcop : IsCoprime V D) :
    IsCoprime F.denom D := by
  rcases hcop with ⟨S, T, hST⟩
  rcases (hF ▸ RatFunc.denom_div_dvd U V) with ⟨Q, hQ⟩
  refine ⟨S * Q, T, ?_⟩
  rw [hQ] at hST
  linear_combination hST

private lemma one_sub_C_mul_X_pow_ne_zero {a : ℕ} (ha : 0 < a) {z : K} (hz : z ≠ 0) :
    (1 - C z * X ^ a : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (by
  have h1 : (1 : K[X]).natDegree < (C z * X ^ a).natDegree := by
    rw [natDegree_one, natDegree_C_mul_X_pow a z hz]
    exact ha
  rw [sub_eq_add_neg, natDegree_add_eq_right_of_natDegree_lt (by simpa using h1),
    natDegree_neg, natDegree_C_mul_X_pow a z hz]
  exact ha)

private lemma isCoprime_one_sub_zPowG (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) {m : ℕ} {deg : Fin m → ℕ}
    {exp : Fin m → (Fin d → ℚ)} (hdeg : ∀ j, 0 < deg j) (hlin : LinearIndependent ℚ exp)
    {i j : Fin m} (hij : i ≠ j) :
    IsCoprime (1 - C (zPowG χ (exp i)) * X ^ deg i) (1 - C (zPowG χ (exp j)) * X ^ deg j) := by
  refine isCoprime_one_sub_C_mul_X_pow fun heq ↦ linearIndependent_pair_smul_ne_zero hlin hij
    (Nat.cast_ne_zero.mpr (hdeg j).ne') (-(deg i : ℚ)) (hχ _ ?_)
  rw [zPowG_add, neg_smul, zPowG_neg, zPowG_qsmul_nat, zPowG_qsmul_nat, heq,
    mul_inv_cancel₀ (pow_ne_zero _ (zPowG_ne_zero χ _))]

private lemma state_ratFunc_eq_div (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp) :
    let sNat := minNegExp st.num
    let V := X ^ sNat * ∏ j ∈ Finset.univ.erase st.s, (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j)
    V ≠ 0 ∧ IsCoprime V (1 - C (zPowG χ (st.exp st.s)) * X ^ st.deg st.s) ∧
      st.numRatFunc χ / st.denRatFunc χ =
        algebraMap K[X] K⟮X⟯ (clearedNumPoly χ sNat st.num) / algebraMap K[X] K⟮X⟯ V := by
  classical
  intro sNat V
  refine ⟨mul_ne_zero (pow_ne_zero _ X_ne_zero) (Finset.prod_ne_zero_iff.mpr fun j _ ↦
      one_sub_C_mul_X_pow_ne_zero (hdeg j) (zPowG_ne_zero χ _)),
    IsCoprime.mul_left (isCoprime_X_pow_one_sub_C_mul_X_pow sNat (hdeg st.s) _)
      (IsCoprime.prod_left fun j hj ↦
        isCoprime_one_sub_zPowG χ hχ hdeg hlin (Finset.mem_erase.mp hj).1), ?_⟩
  rw [CTState.numRatFunc_def, numRatFunc_eq_div χ sNat st.num (fun _ h ↦ le_minNegExp h),
    show st.denRatFunc χ = algebraMap K[X] K⟮X⟯ (∏ j ∈ Finset.univ.erase st.s,
      (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j)) by simp [CTState.denRatFunc_def, map_prod],
    div_div, ← map_mul]

private lemma denom_isCoprime (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp) :
    IsCoprime (st.numRatFunc χ / st.denRatFunc χ).denom
      (1 - C (zPowG χ (st.exp st.s)) * X ^ st.deg st.s) :=
  let ⟨_, hcop, heq⟩ := state_ratFunc_eq_div χ hχ st hdeg hlin
  isCoprime_denom_of_eq_div heq hcop

private lemma one_sub_zPowG_ne_zero (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) {v : Fin d → ℚ} (hv : v ≠ 0) :
    1 - zPowG χ v ≠ 0 := sub_ne_zero.mpr fun h ↦ hv (hχ v h.symm)

private lemma linearIndependent_sub_smul_ne_zero {m : ℕ} {exp : Fin m → (Fin d → ℚ)}
    (hlin : LinearIndependent ℚ exp) {i j : Fin m} (hij : i ≠ j) (q : ℚ) :
    exp i - q • exp j ≠ 0 := by
  rw [show exp i - q • exp j = (1 : ℚ) • exp i + (-q) • exp j by
    rw [one_smul, neg_smul, sub_eq_add_neg]]
  exact linearIndependent_pair_smul_ne_zero hlin hij one_ne_zero _

private lemma numList_denom_isCoprime (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {a : ℕ} (ha : 0 < a)
    (w : K) (L : List (ℤ × (Fin d → ℚ) × K)) :
    IsCoprime ((L.map fun q ↦ RatFunc.C (q.2.2 * zPowG χ q.2.1) *
      (RatFunc.X : K⟮X⟯) ^ q.1).sum).denom (1 - C w * X ^ a) :=
  isCoprime_denom_of_eq_div (numRatFunc_eq_div χ (minNegExp L) L (fun _ h ↦ le_minNegExp h))
    (isCoprime_X_pow_one_sub_C_mul_X_pow (minNegExp L) ha w)

private lemma clearedNumPoly_eval_inv (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (S : ℕ)
    (v : Fin d → ℚ) (L : List (ℤ × (Fin d → ℚ) × K)) (hS : ∀ p ∈ L, (-p.1).toNat ≤ S) :
    (clearedNumPoly χ S L).eval (zPowG χ (-v)) =
      (zPowG χ (-v)) ^ S * (L.map fun p ↦ p.2.2 * zPowG χ (p.2.1 - (p.1 : ℚ) • v)).sum := by
  have hw := zPowG_ne_zero χ (-v)
  induction L with
  | nil => simp [clearedNumPoly]
  | cons p ps ih =>
    have hp := hS p List.mem_cons_self
    have hpow : (zPowG χ (-v)) ^ (p.1 + (S : ℤ)).toNat =
        (zPowG χ (-v)) ^ S * zPowG χ (-(p.1 : ℚ) • v) := by
      rw [← zpow_natCast (zPowG χ (-v)), show ((p.1 + (S : ℤ)).toNat : ℤ) = p.1 + (S : ℤ) by omega,
        zpow_add₀ hw, zpow_natCast, mul_comm ((zPowG χ (-v)) ^ p.1), ← zPowG_qsmul_int]
      simp [neg_smul]
    simp only [clearedNumPoly, List.map_cons, List.sum_cons, eval_add, eval_mul, eval_C, eval_pow,
      eval_X] at ih ⊢
    rw [ih fun q hq ↦ hS q (List.mem_cons_of_mem _ hq), hpow, sub_eq_add_neg, zPowG_add, neg_smul]
    ring

private lemma baseLeaf_sound_deg_one (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp) (h1 : st.deg st.s = 1) :
    (st.baseLeaf).eval χ = st.generalCT χ := by
  classical
  set w := zPowG χ (st.exp st.s)
  have hw := zPowG_ne_zero χ (st.exp st.s)
  let N_eval : K := (st.num.map fun p ↦ p.2.2 * zPowG χ (p.2.1 - (p.1 : ℚ) • st.exp st.s)).sum
  let denList := (List.finRange st.m).filter (· ≠ st.s)
  let V_eval : K := ((denList.map fun j ↦ st.exp j - (st.deg j : ℚ) • st.exp st.s).map
    fun u ↦ 1 - zPowG χ u).prod
  have hVp : V_eval = ∏ j ∈ Finset.univ.erase st.s,
      (1 - zPowG χ (st.exp j - (st.deg j : ℚ) • st.exp st.s)) := by
    dsimp [V_eval]
    rw [List.map_map, ← List.prod_toFinset _ ((List.nodup_finRange st.m).filter _),
      show denList.toFinset = Finset.univ.erase st.s by ext j; simp [denList]]
    rfl
  have hVne : V_eval ≠ 0 := hVp ▸ Finset.prod_ne_zero_iff.mpr fun j hj ↦ one_sub_zPowG_ne_zero χ hχ
    (linearIndependent_sub_smul_ne_zero hlin (Finset.mem_erase.mp hj).1 _)
  obtain ⟨hV_ne, hcopV, hF_eq⟩ := state_ratFunc_eq_div χ hχ st hdeg hlin
  set sNat := minNegExp st.num
  set U := clearedNumPoly χ sNat st.num
  set V := X ^ sNat * ∏ j ∈ Finset.univ.erase st.s, (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j)
  have hwinv : w⁻¹ = zPowG χ (-st.exp st.s) := by simp [w]
  have hU_ev : U.eval w⁻¹ = (w⁻¹) ^ sNat * N_eval :=
    hwinv ▸ clearedNumPoly_eval_inv χ sNat (st.exp st.s) st.num (fun _ h ↦ le_minNegExp h)
  have hV_ev : V.eval w⁻¹ = (w⁻¹) ^ sNat * V_eval := by
    dsimp [V]
    rw [eval_mul, eval_pow, eval_X, hVp, ← coe_evalRingHom, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [coe_evalRingHom, eval_sub, eval_one, eval_mul, eval_C, eval_pow, eval_X, hwinv]
    rw [← zPowG_qsmul_nat χ (st.deg j), ← zPowG_add]
    congr 2
    rw [smul_neg, sub_eq_add_neg]
  let A : K[X] := C (N_eval / V_eval)
  have hdvd : (1 - C w * X ^ 1) ∣ U - A * V := by
    obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show (U - A * V).eval w⁻¹ = 0 by
      rw [eval_sub, eval_mul, hU_ev, hV_ev]; simp only [A, eval_C]; field_simp [hVne]; simp)
    refine ⟨-C w⁻¹ * Q, ?_⟩
    rw [hQ, ← mul_assoc, show (1 - C w * X ^ 1) * (-C w⁻¹) = X - C w⁻¹ by
      rw [pow_one, mul_neg, sub_mul, one_mul, mul_comm (C w * X), ← mul_assoc, ← map_mul,
        inv_mul_cancel₀ hw, map_one, one_mul]
      ring]
  rw [h1] at hcopV
  rw [CTState.generalCT_def, h1, RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd
    one_pos hw hV_ne hF_eq hcopV (by simp [A]) hdvd]
  simp [A, CTState.baseLeaf_def, h1, RatFuncTerm.eval_def, N_eval, V_eval, denList,
    Function.comp_def]

private lemma underlinedConstTerm_zpow_X {a : ℕ} (ha : 0 < a) {w : K} (hw : w ≠ 0) (r : ℤ) :
    RatFunc.underlinedConstTerm a w ((RatFunc.X : K⟮X⟯) ^ r) =
      if (a : ℤ) ∣ r then w ^ (-(r / (a : ℤ))) else 0 := by
  have haz : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  let sNat := (-r).toNat
  have hr_eq : ((r + (sNat : ℤ)).toNat : ℤ) = r + (sNat : ℤ) := by omega
  have hF_eq : (RatFunc.X : K⟮X⟯) ^ r =
      algebraMap K[X] K⟮X⟯ (X ^ (r + (sNat : ℤ)).toNat) / algebraMap K[X] K⟮X⟯ (X ^ sNat) := by
    rw [eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero _ X_ne_zero)), map_pow, map_pow,
      RatFunc.algebraMap_X, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ RatFunc.X_ne_zero, hr_eq]
  let q := r / (a : ℤ)
  let rem := r % (a : ℤ)
  let A : K[X] := C (w ^ (-q)) * X ^ rem.toNat
  have hrem0 := Int.emod_nonneg r haz.ne'
  have hrem1 := Int.emod_lt_of_pos r haz
  have hdiv : ((r + (sNat : ℤ)).toNat : ℤ) = q * (a : ℤ) + ((rem.toNat + sNat : ℕ) : ℤ) := by
    have := Int.mul_ediv_add_emod r (a : ℤ)
    push_cast
    rw [hr_eq, Int.toNat_of_nonneg hrem0]
    change r + (sNat : ℤ) = q * (a : ℤ) + (rem + (sNat : ℤ))
    linarith
  have hdvd : (1 - C w * X ^ a) ∣ X ^ (r + (sNat : ℤ)).toNat - A * X ^ sNat := by
    have hd := one_sub_C_mul_X_pow_dvd_X_pow_sub hw hdiv
    rwa [show A * X ^ sNat = C (w ^ (-q)) * X ^ (rem.toNat + sNat) by
      dsimp [A]; rw [mul_assoc, ← pow_add]]
  rw [RatFunc.underlinedConstTerm_eq_eval_zero_of_dvd ha hw (pow_ne_zero _ X_ne_zero) hF_eq
    (isCoprime_X_pow_one_sub_C_mul_X_pow sNat ha w)
    ((natDegree_C_mul_X_pow_le _ _).trans_lt (by omega)) hdvd, eval_mul, eval_C, eval_pow, eval_X]
  by_cases hd : (a : ℤ) ∣ r
  · have hrem : rem = 0 := Int.emod_eq_zero_of_dvd hd; simp [hd, hrem, q]
  · have h : rem.toNat ≠ 0 := fun h ↦ hd (Int.dvd_of_emod_eq_zero (by omega)); simp [hd, h]

private lemma baseLeaf_sound_m_one (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hm : st.m = 1) (hne1 : st.deg st.s ≠ 1) :
    (st.baseLeaf).eval χ = st.generalCT χ := by
  have hden1 : st.denRatFunc χ = 1 := by
    rw [CTState.denRatFunc_def, show Finset.univ.erase st.s = ∅ from by
      ext j; simp [Fin.ext (by have := j.isLt; have := st.s.isLt; omega : j.1 = st.s.1)],
      Finset.prod_empty]
  rw [CTState.generalCT_def, hden1, div_one, CTState.numRatFunc_def]
  simp only [CTState.baseLeaf_def, hne1, ↓reduceIte,
    RatFuncTerm.eval_def, List.map_nil, List.prod_nil, div_one]
  congr 1
  have ha := hdeg st.s
  set w := zPowG χ (st.exp st.s)
  have hw := zPowG_ne_zero χ (st.exp st.s)
  suffices hsum : ∀ L : List (ℤ × (Fin d → ℚ) × K), RatFunc.underlinedConstTerm (st.deg st.s) w
      ((L.map fun p ↦ RatFunc.C (p.2.2 * zPowG χ p.2.1) * (RatFunc.X : K⟮X⟯) ^ p.1).sum) =
      (((L.filter fun p ↦ (st.deg st.s : ℤ) ∣ p.1).map fun p ↦ (p.2.1 -
        ((p.1 / (st.deg st.s : ℤ) : ℤ) : ℚ) • st.exp st.s, p.2.2)).map
        fun p ↦ p.2 * zPowG χ p.1).sum from (hsum st.num).symm
  intro L
  induction L with
  | nil => simp
  | cons p ps ih =>
    have hterm_cop : ∀ (c : K) (r : ℤ), IsCoprime (RatFunc.C c * (RatFunc.X : K⟮X⟯) ^ r).denom
        (1 - C w * X ^ st.deg st.s) := fun c r ↦ by
      simpa using numList_denom_isCoprime χ ha w [(r, 0, c)]
    rw [List.map_cons, List.sum_cons, RatFunc.underlinedConstTerm_add ha hw (hterm_cop _ _)
      (numList_denom_isCoprime χ ha w ps), ih, ← RatFunc.smul_eq_C_mul,
      RatFunc.underlinedConstTerm_smul ha hw _ (by simpa using hterm_cop 1 p.1),
      underlinedConstTerm_zpow_X ha hw]
    by_cases hd : (st.deg st.s : ℤ) ∣ p.1
    · simp only [hd, ↓reduceIte, List.filter_cons, decide_true, List.map_cons, List.sum_cons]
      congr 1
      rw [sub_eq_add_neg, zPowG_add, zPowG_neg, zPowG_qsmul_int, zpow_neg, mul_assoc]
    · simp [hd]

private lemma zPowG_shift_split (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (α β : Fin d → ℚ) (ℓ : ℤ) :
    zPowG χ α = zPowG χ (α - (ℓ : ℚ) • β) * (zPowG χ β) ^ ℓ := by
  rw [sub_eq_add_neg, zPowG_add, zPowG_neg, zPowG_qsmul_int, mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ (zPowG_ne_zero χ _)), mul_one]

private lemma reduceZero_factor_dvd (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (j : Fin st.m) (hj : j ∈ st.reduceZeroList) :
    let w : K := zPowG χ (st.exp st.s)
    let p := sremMod (st.deg j : ℤ) (st.deg st.s)
    (1 - C w * X ^ st.deg st.s) ∣ ((1 - C (zPowG χ (st.exp j)) * X ^ st.deg j) -
      C (1 - zPowG χ (st.exp j - (p.1 : ℚ) • st.exp st.s))) := by
  intro w p
  have hc0 : p.2 = 0 := (CTState.mem_reduceZeroList_iff.mp hj).2
  have hspec := (sremMod_spec (r := (st.deg j : ℤ)) (hdeg st.s)).1
  have h0_eq : (0 : ℤ) = (-p.1) * (st.deg st.s : ℤ) + (st.deg j : ℤ) := by
    change (st.deg j : ℤ) = p.1 * (st.deg st.s : ℤ) + p.2 at hspec
    linarith
  have hdvd := one_sub_C_mul_X_pow_dvd_X_pow_sub (w := w) (zPowG_ne_zero χ _) h0_eq
  rw [pow_zero, neg_neg] at hdvd
  rw [show (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j) -
      C (1 - zPowG χ (st.exp j - (p.1 : ℚ) • st.exp st.s)) =
      C (zPowG χ (st.exp j - (p.1 : ℚ) • st.exp st.s)) * (1 - C (w ^ p.1) * X ^ st.deg j) by
    rw [zPowG_shift_split χ (st.exp j) (st.exp st.s) p.1, map_sub, map_one, map_mul]; ring]
  exact dvd_mul_of_dvd_right hdvd _

private lemma reduceZeroList_prod_dvd (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) :
    let D_s : K[X] := 1 - C (zPowG χ (st.exp st.s)) * X ^ st.deg st.s
    let Q : Fin st.m → K[X] := fun j ↦ 1 - C (zPowG χ (st.exp j)) * X ^ st.deg j
    let c_zero : K := (st.reduceZeroList.map fun j ↦ 1 - zPowG χ (st.exp j -
      ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s)).prod
    D_s ∣ (st.reduceZeroList.map Q).prod - C c_zero := by
  intro D_s Q c_zero
  have hC : C c_zero = (st.reduceZeroList.map fun j ↦ C (1 - zPowG χ (st.exp j -
      ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s))).prod := by
    dsimp [c_zero]
    induction st.reduceZeroList with
    | nil => simp
    | cons _ _ ih => rw [List.map_cons, List.prod_cons, map_mul, ih]; rfl
  rw [hC, list_map_prod, list_map_prod]
  exact dvd_prod_sub_prod Finset.univ D_s _ _ fun k _ ↦
    reduceZero_factor_dvd χ st hdeg _ (List.getElem_mem k.2)

private lemma reduceActive_factor_dvd (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (k : Fin st.reduceActiveList.length) :
    let j := st.reduceActiveList[k]
    let p := sremMod (st.deg j : ℤ) (st.deg st.s)
    let β' := st.exp j - (p.1 : ℚ) • st.exp st.s
    let S_k : ℕ := if p.2 < 0 then (-p.2).toNat else 0
    let fac_k : K := if p.2 < 0 then -zPowG χ β' else 1
    let D'_k : K[X] := 1 - C (zPowG χ (st.reduceActiveExp k)) * X ^ st.reduceActiveDeg k
    (1 - C (zPowG χ (st.exp st.s)) * X ^ st.deg st.s) ∣
      (X ^ S_k * (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j) - C fac_k * D'_k) := by
  intro j p β' S_k fac_k D'_k
  set w : K := zPowG χ (st.exp st.s)
  have hw := zPowG_ne_zero χ (st.exp st.s)
  have hspec := (sremMod_spec (r := (st.deg j : ℤ)) (hdeg st.s)).1
  have hexp := zPowG_shift_split χ (st.exp j) (st.exp st.s) p.1
  by_cases hneg : p.2 < 0
  · have hS : S_k = (-p.2).toNat := ite_eq_left hneg
    have hdeg_k : st.reduceActiveDeg k = S_k := by
      rw [CTState.reduceActiveDeg_def]
      change p.2.natAbs = S_k
      rw [hS]
      omega
    have hzz : C (zPowG χ β') * C (zPowG χ β')⁻¹ = (1 : K[X]) := by
      rw [← map_mul, mul_inv_cancel₀ (zPowG_ne_zero χ _), map_one]
    have hD_eq : C fac_k * D'_k = X ^ S_k - C (zPowG χ β') := by
      dsimp [D'_k]
      rw [show fac_k = -zPowG χ β' from ite_eq_left hneg,
        show st.reduceActiveExp k = -β' by rw [CTState.reduceActiveExp_def]; exact ite_eq_left hneg,
        hdeg_k, zPowG_neg, map_neg,
        show -C (zPowG χ β') * (1 - C (zPowG χ β')⁻¹ * X ^ S_k) =
          -C (zPowG χ β') + (C (zPowG χ β') * C (zPowG χ β')⁻¹) * X ^ S_k by ring, hzz]
      ring
    have h0_eq : (0 : ℤ) = (-p.1) * (st.deg st.s : ℤ) + ((st.deg j + S_k : ℕ) : ℤ) := by
      have : (S_k : ℤ) = -p.2 := by rw [hS]; omega
      push_cast
      change (st.deg j : ℤ) = p.1 * (st.deg st.s : ℤ) + p.2 at hspec
      linarith
    have hdvd := one_sub_C_mul_X_pow_dvd_X_pow_sub (w := w) hw h0_eq
    rw [pow_zero, neg_neg] at hdvd
    rw [show X ^ S_k * (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j) - C fac_k * D'_k =
      C (zPowG χ β') * (1 - C (w ^ p.1) * X ^ (st.deg j + S_k)) by
      rw [hD_eq, hexp, map_mul, pow_add]; ring]
    exact dvd_mul_of_dvd_right hdvd _
  · push Not at hneg
    have hdeg_k : st.reduceActiveDeg k = p.2.toNat := by
      rw [CTState.reduceActiveDeg_def]
      change p.2.natAbs = p.2.toNat
      omega
    have hA_eq : ((p.2.toNat : ℕ) : ℤ) = (-p.1) * (st.deg st.s : ℤ) + (st.deg j : ℤ) := by
      rw [Int.toNat_of_nonneg hneg]
      change (st.deg j : ℤ) = p.1 * (st.deg st.s : ℤ) + p.2 at hspec
      linarith
    have hdvd := one_sub_C_mul_X_pow_dvd_X_pow_sub (w := w) hw hA_eq
    rw [neg_neg] at hdvd
    rw [show X ^ S_k * (1 - C (zPowG χ (st.exp j)) * X ^ st.deg j) - C fac_k * D'_k =
      C (zPowG χ β') * (X ^ p.2.toNat - C (w ^ p.1) * X ^ st.deg j) by
      dsimp [D'_k]
      rw [show S_k = 0 from ite_eq_right (not_lt.mpr hneg), pow_zero, one_mul,
        show fac_k = 1 from ite_eq_right (not_lt.mpr hneg), map_one, one_mul,
        show st.reduceActiveExp k = β' by
          rw [CTState.reduceActiveExp_def]; exact ite_eq_right (not_lt.mpr hneg),
        hdeg_k, hexp, map_mul]
      ring]
    exact dvd_mul_of_dvd_right hdvd _

private lemma reduceCoeff_helper_ne_zero (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hlin : LinearIndependent ℚ st.exp) :
    (st.reduceZeroList.map fun j ↦ 1 - zPowG χ (st.exp j -
      ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s)).prod ≠ 0 := by
  rw [list_map_prod, Finset.prod_ne_zero_iff]
  intro k _
  exact one_sub_zPowG_ne_zero χ hχ (linearIndependent_sub_smul_ne_zero hlin
    (CTState.mem_reduceZeroList_iff.mp (List.getElem_mem k.2)).1 _)

private lemma reduceZeroState_sound (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
    (hactive : st.reduceActiveList = []) :
    (st.reduceZeroState χ).generalCT χ = st.generalCT χ := by
  classical
  have ha := hdeg st.s
  set w := zPowG χ (st.exp st.s)
  have hw := zPowG_ne_zero χ (st.exp st.s)
  let D_s : K[X] := 1 - C w * X ^ st.deg st.s
  let c_zero : K := (st.reduceZeroList.map fun j ↦ 1 - zPowG χ (st.exp j -
    ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s)).prod
  have hc_zero := reduceCoeff_helper_ne_zero χ hχ st hlin
  obtain ⟨hV_old_ne, hcop_old, hF_old⟩ := state_ratFunc_eq_div χ hχ st hdeg hlin
  set sNat := minNegExp st.num
  set U := clearedNumPoly χ sNat st.num
  set Q : Fin st.m → K[X] := fun j ↦ 1 - C (zPowG χ (st.exp j)) * X ^ st.deg j
  set V_old := X ^ sNat * ∏ j ∈ Finset.univ.erase st.s, Q j
  have hdvd_prod : D_s ∣ (∏ j ∈ Finset.univ.erase st.s, Q j) - C c_zero := by
    have hzp : Finset.univ.erase st.s = st.reduceZeroList.toFinset := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, List.mem_toFinset,
        CTState.mem_reduceZeroList_iff]
      refine ⟨fun hjs ↦ ⟨hjs, by_contra fun hne ↦ ?_⟩, fun h ↦ h.1⟩
      have hmem := CTState.mem_reduceActiveList_iff.mpr ⟨hjs, hne⟩
      rw [hactive] at hmem
      cases hmem
    rw [hzp, List.prod_toFinset Q st.reduceZeroList_nodup]
    exact reduceZeroList_prod_dvd χ st hdeg
  have hdvd_cross : D_s ∣ (C c_zero * U) * X ^ sNat - U * V_old := by
    rw [show (C c_zero * U) * X ^ sNat - U * V_old =
      -(U * X ^ sNat * ((∏ j ∈ Finset.univ.erase st.s, Q j) - C c_zero)) by dsimp [V_old]; ring]
    exact dvd_neg.mpr (dvd_mul_of_dvd_right hdvd_prod _)
  have hcongr := underlinedConstTerm_congr_mod
    (F := c_zero • (st.numRatFunc χ / st.denRatFunc χ))
    (G := (st.reduceZeroState χ).numRatFunc χ / (st.reduceZeroState χ).denRatFunc χ)
    ha hw hV_old_ne (pow_ne_zero _ X_ne_zero)
    (by rw [hF_old, RatFunc.smul_eq_C_mul, ← RatFunc.algebraMap_C, ← mul_div_assoc, ← map_mul])
    (by
      have h0 : (Finset.univ.erase (st.reduceZeroState χ).s :
          Finset (Fin (st.reduceZeroState χ).m)) = ∅ := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty,
          iff_false, not_not]
        apply Fin.ext
        have hx : x.1 < 1 := lt_of_lt_of_eq x.isLt (CTState.reduceZeroState_m χ st)
        have hs := congrArg Fin.val (CTState.reduceZeroState_s χ st)
        change (st.reduceZeroState χ).s.1 = 0 at hs
        omega
      rw [CTState.denRatFunc_def, h0, Finset.prod_empty, div_one,
        CTState.numRatFunc_def, CTState.reduceZeroState_num]
      exact numRatFunc_eq_div χ sNat st.num (fun _ h ↦ le_minNegExp h))
    hcop_old (isCoprime_X_pow_one_sub_C_mul_X_pow sNat ha w) hdvd_cross
  have hsmul := RatFunc.underlinedConstTerm_smul ha hw c_zero (denom_isCoprime χ hχ st hdeg hlin)
  rw [CTState.generalCT_def, CTState.generalCT_def]
  simp only [CTState.reduceZeroState_deg, CTState.reduceZeroState_s, CTState.reduceZeroState_exp,
    CTState.reduceZeroState_coeff]
  change st.reduceCoeff χ * RatFunc.underlinedConstTerm (st.deg st.s) w _ = st.coeff * _
  rw [← hcongr, hsmul, CTState.reduceCoeff_def, list_map_prod_inv]
  change (st.coeff * c_zero⁻¹) * (c_zero * _) = _
  rw [mul_assoc, ← mul_assoc c_zero⁻¹ c_zero, inv_mul_cancel₀ hc_zero, one_mul]

private lemma reduceBranch_sound (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
    (hactive : st.reduceActiveList ≠ []) :
    (∑ i : Fin st.reduceActiveList.length, (st.reduceChild χ i).generalCT χ) = st.generalCT χ := by
  classical
  have ha := hdeg st.s
  set A := st.reduceActiveList
  have hA_pos : 0 < A.length := List.length_pos_iff_ne_nil.mpr hactive
  set w := zPowG χ (st.exp st.s)
  have hw := zPowG_ne_zero χ (st.exp st.s)
  let D_s : K[X] := 1 - C w * X ^ st.deg st.s
  let c_zero : K := (st.reduceZeroList.map fun j ↦ 1 - zPowG χ (st.exp j -
    ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s)).prod
  have hc_zero := reduceCoeff_helper_ne_zero χ hχ st hlin
  let S_k : Fin A.length → ℕ := fun k ↦
    let c := (sremMod (st.deg A[k] : ℤ) (st.deg st.s)).2
    if c < 0 then (-c).toNat else 0
  let S_tot : ℕ := ∑ k : Fin A.length, S_k k
  have hS_tot_eq : (S_tot : ℤ) = st.reduceShiftR := by
    rw [CTState.reduceShiftR_def]
    dsimp [S_tot]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [S_k]
    split_ifs with hc <;> [exact Int.toNat_of_nonneg (by omega); simp]
  let fac_k : Fin A.length → K := fun k ↦
    let p := sremMod (st.deg A[k] : ℤ) (st.deg st.s)
    if p.2 < 0 then -zPowG χ (st.exp A[k] - (p.1 : ℚ) • st.exp st.s) else 1
  let c_act : K := ∏ k : Fin A.length, fac_k k
  have hc_act_inv : c_act * st.reduceShiftSgn * zPowG χ st.reduceShiftM = 1 := by
    rw [CTState.reduceShiftM_def, zPowG_sum, CTState.reduceShiftSgn_def]
    dsimp [c_act]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ ↦ ?_
    dsimp [fac_k, A]
    split_ifs
    · rw [zPowG_neg, mul_neg, mul_one, neg_neg, mul_inv_cancel₀ (zPowG_ne_zero χ _)]
    · rw [one_mul, one_mul, zPowG_zero]
  let D'_k : Fin A.length → K[X] :=
    fun k ↦ 1 - C (zPowG χ (st.reduceActiveExp k)) * X ^ st.reduceActiveDeg k
  let V_act : K[X] := ∏ k : Fin A.length, D'_k k
  obtain ⟨hV_old_ne, hcop_old, hF_old_div⟩ := state_ratFunc_eq_div χ hχ st hdeg hlin
  set sNat := minNegExp st.num
  set U_old := clearedNumPoly χ sNat st.num
  set Q : Fin st.m → K[X] := fun j ↦ 1 - C (zPowG χ (st.exp j)) * X ^ st.deg j
  set V_old := X ^ sNat * ∏ j ∈ Finset.univ.erase st.s, Q j
  have hV_act_ne : V_act ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦
    one_sub_C_mul_X_pow_ne_zero (by
      rw [CTState.reduceActiveDeg_def]
      exact Int.natAbs_pos.mpr (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem k.2)).2)
      (zPowG_ne_zero χ _)
  let a_all : Fin (A.length + 1) → ℕ := Fin.cons (st.deg st.s) st.reduceActiveDeg
  let e_all : Fin (A.length + 1) → (Fin d → ℚ) := Fin.cons (st.exp st.s) st.reduceActiveExp
  have hdeg_all : ∀ x : Fin (A.length + 1), 0 < a_all x :=
    st.reduceChild_deg_pos χ hdeg ⟨0, hA_pos⟩
  have hlin_all : LinearIndependent ℚ e_all := st.linearIndependent_reduceChild χ hlin ⟨0, hA_pos⟩
  have hcop_act : IsCoprime V_act D_s := IsCoprime.prod_left fun k _ ↦
    isCoprime_one_sub_zPowG χ hχ hdeg_all hlin_all (i := k.succ) (j := 0) (Fin.succ_ne_zero k)
  let mapFn : ℤ × (Fin d → ℚ) × K → ℤ × (Fin d → ℚ) × K := fun p ↦
    let q := remMod (p.1 + st.reduceShiftR) (st.deg st.s)
    (q.2, p.2.1 + st.reduceShiftM - (q.1 : ℚ) • st.exp st.s, p.2.2 * st.reduceShiftSgn)
  let N_pos : K[X] := clearedNumPoly χ 0 (st.num.map mapFn)
  have hN_pos_0 : N_pos.eval 0 = 0 := by
    dsimp [N_pos, clearedNumPoly]
    rw [eval_listSum, List.map_map, List.map_map]
    refine List.sum_eq_zero fun x hx ↦ ?_
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    have hq1 := (remMod_spec (r := p.1 + st.reduceShiftR) ha).2.1
    dsimp only [Function.comp_apply, mapFn]
    rw [eval_mul, eval_pow, eval_X, zero_pow (by omega), mul_zero]
  have hN_pos_deg : N_pos = 0 ∨
      N_pos.natDegree < st.deg st.s + ∑ k : Fin A.length, st.reduceActiveDeg k := by
    right
    have hle : N_pos.natDegree ≤ st.deg st.s := by
      dsimp [N_pos, clearedNumPoly, mapFn]
      simp only [List.map_map]
      refine natDegree_list_sum_le _ _ fun t ht ↦ ?_
      rcases List.mem_map.mp ht with ⟨p, _, rfl⟩
      have hq2 := (remMod_spec (r := p.1 + st.reduceShiftR) ha).2.2
      exact (natDegree_C_mul_X_pow_le _ _).trans (by dsimp; omega)
    have hsum_pos : 0 < ∑ k : Fin A.length, st.reduceActiveDeg k := Finset.sum_pos' (fun _ _ ↦
      Nat.zero_le _) ⟨⟨0, hA_pos⟩, Finset.mem_univ _, by
        rw [CTState.reduceActiveDeg_def]
        exact Int.natAbs_pos.mpr (CTState.mem_reduceActiveList_iff.mp (List.getElem_mem hA_pos)).2⟩
    omega
  have hdvd_den :
      D_s ∣ X ^ S_tot * (∏ j ∈ Finset.univ.erase st.s, Q j) - C (c_zero * c_act) * V_act := by
    rw [st.prod_erase_eq_zeroList_mul_activeList Q]
    have hX : (X : K[X]) ^ S_tot = ∏ k : Fin A.length, (X : K[X]) ^ S_k k := by
      dsimp [S_tot]; rw [Finset.prod_pow_eq_pow_sum]
    have hact_dvd : D_s ∣ (∏ k : Fin A.length, X ^ S_k k * Q A[k]) - C c_act * V_act := by
      rw [show C c_act * V_act = ∏ k : Fin A.length, C (fac_k k) * D'_k k by
        dsimp [c_act, V_act]; rw [map_prod, ← Finset.prod_mul_distrib]]
      exact dvd_prod_sub_prod Finset.univ D_s _ _ fun k _ ↦ reduceActive_factor_dvd χ st hdeg k
    rw [show X ^ S_tot * ((st.reduceZeroList.map Q).prod * ∏ k : Fin A.length, Q A[k]) -
        C (c_zero * c_act) * V_act = ((st.reduceZeroList.map Q).prod - C c_zero) *
          (∏ k : Fin A.length, X ^ S_k k * Q A[k]) + C c_zero * ((∏ k : Fin A.length,
          X ^ S_k k * Q A[k]) - C c_act * V_act) by rw [hX, Finset.prod_mul_distrib, map_mul]; ring]
    exact dvd_add (dvd_mul_of_dvd_left (reduceZeroList_prod_dvd χ st hdeg) _)
      (dvd_mul_of_dvd_right hact_dvd _)
  have hdvd_num : D_s ∣ U_old * X ^ S_tot - C c_act * N_pos * X ^ sNat := by
    suffices haux : ∀ L : List (ℤ × (Fin d → ℚ) × K), (∀ p ∈ L, (-p.1).toNat ≤ sNat) →
        D_s ∣ clearedNumPoly χ sNat L * X ^ S_tot - C c_act * clearedNumPoly χ 0 (L.map mapFn) *
          X ^ sNat from haux st.num fun _ h ↦ le_minNegExp h
    intro L hL
    induction L with
    | nil => simp [clearedNumPoly]
    | cons p ps ih =>
      simp only [clearedNumPoly, List.map_cons, List.sum_cons, add_mul, mul_add]
      rw [add_sub_add_comm]
      refine dvd_add ?_ (ih fun q hq ↦ hL q (List.mem_cons_of_mem _ hq))
      set q := remMod (p.1 + st.reduceShiftR) (st.deg st.s)
      have hq_spec : p.1 + st.reduceShiftR = q.1 * (st.deg st.s : ℤ) + q.2 :=
        (remMod_spec (r := p.1 + st.reduceShiftR) ha).1
      have hq1 : 1 ≤ q.2 := (remMod_spec (r := p.1 + st.reduceShiftR) ha).2.1
      have hp_nonneg := hL p List.mem_cons_self
      have hAB : ((p.1 + (sNat : ℤ)).toNat + S_tot : ℤ) =
          q.1 * (st.deg st.s : ℤ) + ((q.2 + (0 : ℕ) : ℤ).toNat + sNat : ℤ) := by
        have h1 : ((p.1 + (sNat : ℤ)).toNat : ℤ) = p.1 + (sNat : ℤ) := by omega
        have h2 : ((q.2 + (0 : ℕ) : ℤ).toNat : ℤ) = q.2 := by
          rw [Nat.cast_zero, add_zero, Int.toNat_of_nonneg (by omega)]
        rw [h1, h2, hS_tot_eq]
        linarith
      have hC_mul : C c_act * C (p.2.2 * st.reduceShiftSgn *
          zPowG χ (p.2.1 + st.reduceShiftM - (q.1 : ℚ) • st.exp st.s)) =
          C (p.2.2 * zPowG χ p.2.1) * C (w ^ (-q.1)) := by
        rw [← map_mul, ← map_mul]
        congr 1
        rw [sub_eq_add_neg, zPowG_add, zPowG_add, zPowG_neg, zPowG_qsmul_int,
          show (zPowG χ (st.exp st.s)) ^ q.1 = w ^ q.1 from rfl, zpow_neg]
        linear_combination (p.2.2 * zPowG χ p.2.1 * (w ^ q.1)⁻¹) * hc_act_inv
      have hdiff : C (p.2.2 * zPowG χ p.2.1) * X ^ (p.1 + (sNat : ℤ)).toNat * X ^ S_tot -
          C c_act * (C ((mapFn p).2.2 * zPowG χ (mapFn p).2.1) * X ^ ((mapFn p).1 + (0 : ℕ) :
            ℤ).toNat) * X ^ sNat = C (p.2.2 * zPowG χ p.2.1) * (X ^ ((p.1 + (sNat : ℤ)).toNat +
              S_tot) - C (w ^ (-q.1)) * X ^ ((q.2 + (0 : ℕ) : ℤ).toNat + sNat)) := by
        dsimp [mapFn]
        simp only [add_zero, pow_add]
        linear_combination -(X ^ q.2.toNat * X ^ sNat) * hC_mul
      rw [hdiff]
      exact dvd_mul_of_dvd_right (one_sub_C_mul_X_pow_dvd_X_pow_sub hw hAB) _
  have hXS := RatFunc.algebraMap_ne_zero (pow_ne_zero S_tot X_ne_zero : (X ^ S_tot : K[X]) ≠ 0)
  have hF_cz : c_zero • (st.numRatFunc χ / st.denRatFunc χ) = algebraMap K[X] K⟮X⟯
      (C c_zero * U_old * X ^ S_tot) / algebraMap K[X] K⟮X⟯ (V_old * X ^ S_tot) := by
    rw [hF_old_div, RatFunc.smul_eq_C_mul, ← RatFunc.algebraMap_C, ← mul_div_assoc, ← map_mul,
      map_mul (algebraMap K[X] K⟮X⟯) _ (X ^ S_tot),
      map_mul (algebraMap K[X] K⟮X⟯) V_old (X ^ S_tot), mul_div_mul_right _ _ hXS]
  have hdvd_cross : D_s ∣ (C c_zero * U_old * X ^ S_tot) * V_act - N_pos * (V_old * X ^ S_tot) := by
    rw [show (C c_zero * U_old * X ^ S_tot) * V_act - N_pos * (V_old * X ^ S_tot) =
      C c_zero * V_act * (U_old * X ^ S_tot - C c_act * N_pos * X ^ sNat) - N_pos * X ^ sNat *
        (X ^ S_tot * (∏ j ∈ Finset.univ.erase st.s, Q j) - C (c_zero * c_act) * V_act) by
      dsimp [V_old]; rw [map_mul C]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd_num _) (dvd_mul_of_dvd_right hdvd_den _)
  have hcongr := underlinedConstTerm_congr_mod ha hw (mul_ne_zero hV_old_ne
    (pow_ne_zero _ X_ne_zero)) hV_act_ne hF_cz rfl (IsCoprime.mul_left hcop_old
    (isCoprime_X_pow_one_sub_C_mul_X_pow S_tot ha w)) hcop_act hdvd_cross
  have hsmul := RatFunc.underlinedConstTerm_smul ha hw c_zero (denom_isCoprime χ hχ st hdeg hlin)
  let z_all : Fin (A.length + 1) → K := fun x ↦ zPowG χ (e_all x)
  let D_all : Fin (A.length + 1) → K[X] := fun x ↦ 1 - C (z_all x) * X ^ a_all x
  have hz_all : ∀ x ∈ (Finset.univ : Finset (Fin (A.length + 1))), z_all x ≠ 0 :=
    fun x _ ↦ zPowG_ne_zero χ _
  have hneg := RatFunc.underlinedConstTerm_eq_neg_sum_of_proper
    (Finset.univ : Finset (Fin (A.length + 1))) (Finset.mem_univ (0 : Fin (A.length + 1)))
    a_all (fun x _ ↦ hdeg_all x) z_all hz_all
    (fun x _ y _ hxy ↦ isCoprime_one_sub_zPowG χ hχ hdeg_all hlin_all hxy)
    hN_pos_0 (by rw [Fin.sum_univ_succ]; exact hN_pos_deg)
  dsimp only at hneg
  have hD_ne : ∀ x, algebraMap K[X] K⟮X⟯ (D_all x) ≠ 0 := fun x ↦ RatFunc.algebraMap_ne_zero
    (one_sub_C_mul_X_pow_ne_zero (hdeg_all x) (hz_all x (Finset.mem_univ x)))
  have hLHS : (algebraMap K[X] K⟮X⟯ N_pos /
      ∏ x : Fin (A.length + 1), algebraMap K[X] K⟮X⟯ (D_all x)) * algebraMap K[X] K⟮X⟯ (D_all 0) =
      algebraMap K[X] K⟮X⟯ N_pos / algebraMap K[X] K⟮X⟯ V_act := by
    have hp : (∏ x : Fin (A.length + 1), algebraMap K[X] K⟮X⟯ (D_all x)) =
        algebraMap K[X] K⟮X⟯ (D_all 0) * algebraMap K[X] K⟮X⟯ V_act := by
      rw [Fin.prod_univ_succ]
      congr 1
      dsimp [V_act, D_all, D'_k, z_all, a_all, e_all]
      rw [map_prod]
      rfl
    rw [hp]
    field_simp [hD_ne 0, RatFunc.algebraMap_ne_zero hV_act_ne]
  have h_erase : Finset.univ.erase (0 : Fin (A.length + 1)) = Finset.univ.image Fin.succ := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
    exact ⟨fun hx ↦ ⟨Fin.pred x hx, Fin.succ_pred x hx⟩, fun ⟨k, hk⟩ ↦ hk ▸ Fin.succ_ne_zero k⟩
  rw [hLHS, h_erase, Finset.sum_image (fun x _ y _ h ↦ Fin.succ_injective _ h)] at hneg
  have hnum_rf : ∀ i : Fin A.length,
      (st.reduceChild χ i).numRatFunc χ = -algebraMap K[X] K⟮X⟯ N_pos := fun i ↦ by
    rw [CTState.numRatFunc_def, CTState.reduceChild_num, CTState.reduceNum_def]
    dsimp [N_pos, clearedNumPoly, mapFn]
    induction st.num with
    | nil => simp
    | cons p ps ih =>
      have hq1 := (remMod_spec (r := p.1 + st.reduceShiftR) ha).2.1
      simp only [List.map_cons, List.sum_cons, map_add, neg_add, ih]
      congr 1
      simp only [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, map_neg, neg_mul]
      rw [← zpow_natCast, show (((remMod (p.1 + st.reduceShiftR) (st.deg st.s)).2 + 0 : ℤ).toNat
        : ℤ) = (remMod (p.1 + st.reduceShiftR) (st.deg st.s)).2 by omega]
  have hRHS : ∀ i : Fin A.length, (st.reduceChild χ i).generalCT χ = (st.coeff * c_zero⁻¹) *
      RatFunc.underlinedConstTerm (a_all i.succ) (z_all i.succ) (-(algebraMap K[X] K⟮X⟯ N_pos /
        ∏ x : Fin (A.length + 1), algebraMap K[X] K⟮X⟯ (D_all x)) *
        algebraMap K[X] K⟮X⟯ (D_all i.succ)) := fun i ↦ by
    rw [CTState.generalCT_def, CTState.reduceChild_coeff, CTState.reduceCoeff_def,
      list_map_prod_inv, hnum_rf i]
    have hden_eq : (st.reduceChild χ i).denRatFunc χ =
        ∏ x ∈ Finset.univ.erase i.succ, algebraMap K[X] K⟮X⟯ (D_all x) := by
      rw [CTState.denRatFunc_def]
      exact Finset.prod_congr rfl fun x _ ↦ by
        simp [D_all, z_all, a_all, e_all, map_sub, map_one, map_mul, map_pow,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    have hsplit : (∏ x : Fin (A.length + 1), algebraMap K[X] K⟮X⟯ (D_all x)) =
        algebraMap K[X] K⟮X⟯ (D_all i.succ) * (st.reduceChild χ i).denRatFunc χ := by
      rw [hden_eq, Finset.mul_prod_erase Finset.univ (fun x ↦ algebraMap K[X] K⟮X⟯ (D_all x))
        (Finset.mem_univ i.succ)]
    congr 1
    rw [hsplit, show -algebraMap K[X] K⟮X⟯ N_pos / (st.reduceChild χ i).denRatFunc χ =
        -(algebraMap K[X] K⟮X⟯ N_pos / (algebraMap K[X] K⟮X⟯ (D_all i.succ) *
          (st.reduceChild χ i).denRatFunc χ)) * algebraMap K[X] K⟮X⟯ (D_all i.succ) by
      rw [neg_div, neg_mul]
      congr 1
      rw [div_mul_eq_mul_div, mul_comm (algebraMap K[X] K⟮X⟯ N_pos),
        mul_div_mul_left _ _ (hD_ne i.succ)]]
    rfl
  rw [Finset.sum_congr rfl fun i _ ↦ hRHS i, ← Finset.mul_sum]
  change (st.coeff * c_zero⁻¹) * _ = _
  rw [← hneg]
  change (st.coeff * c_zero⁻¹) * RatFunc.underlinedConstTerm (st.deg st.s) w _ = _
  rw [← hcongr, hsmul, ← mul_assoc, mul_assoc st.coeff c_zero⁻¹ c_zero,
    inv_mul_cancel₀ hc_zero, mul_one, CTState.generalCT_def]

private lemma zpow_sum_finset {G : Type*} [CommGroupWithZero G] {ι : Type*} (s : Finset ι)
    (x : G) (hx : x ≠ 0) (f : ι → ℤ) : x ^ (∑ i ∈ s, f i) = ∏ i ∈ s, x ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add₀ hx, ih]

private lemma keyChild_sound (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0) (st : CTState K d)
    (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
    {u : ℤ} (hu : u ≠ 0) (hcop : Nat.Coprime u.natAbs (st.deg st.s)) :
    (st.keyChild u).generalCT χ = st.generalCT χ := by
  classical
  have ha := hdeg st.s
  set w := zPowG χ ((st.keyChild u).exp (st.keyChild u).s)
  have hw := zPowG_ne_zero χ ((st.keyChild u).exp (st.keyChild u).s)
  have hwu : w ^ u = zPowG χ (st.exp st.s) := by
    rw [show w = zPowG χ ((u : ℚ)⁻¹ • st.exp st.s) by dsimp [w]; simp,
      ← zPowG_zsmul]
    congr 1
    ext r
    simp [Int.cast_ne_zero.mpr hu]
  have hkt := RatFunc.underlinedConstTerm_keyTransform ha hw hu hcop
    (by rw [hwu]; exact denom_isCoprime χ hχ st hdeg hlin)
  rw [hwu] at hkt
  let φ := RatFunc.substZPow (K := K) u hu
  have hφ_rat : φ (st.numRatFunc χ / st.denRatFunc χ) =
      (st.keyChild u).numRatFunc χ / (st.keyChild u).denRatFunc χ := by
    by_cases hu_neg : u < 0
    · let sr : ℤ := ∑ j ∈ Finset.univ.erase st.s, (st.deg j * u.natAbs : ℤ)
      let sm : Fin d → ℚ := -∑ j ∈ Finset.univ.erase st.s, st.exp j
      let sgn : K := (-1 : K) ^ (Finset.univ.erase st.s).card
      let fac : K⟮X⟯ := RatFunc.C (sgn * zPowG χ sm) * (RatFunc.X : K⟮X⟯) ^ sr
      have hX : (RatFunc.X : K⟮X⟯) ≠ 0 := RatFunc.X_ne_zero
      have hfac : fac ≠ 0 := mul_ne_zero (((RingHom.injective (RatFunc.C : K →+* K⟮X⟯)).ne_iff'
        (map_zero _)).mpr (mul_ne_zero (pow_ne_zero _ (by norm_num)) (zPowG_ne_zero χ _)))
        (zpow_ne_zero _ hX)
      have hnum_neg : φ (st.numRatFunc χ) * fac = (st.keyChild u).numRatFunc χ := by
        rw [CTState.numRatFunc_def, CTState.numRatFunc_def, CTState.keyChild_num,
          ite_eq_left hu_neg]
        induction st.num with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, map_add, add_mul, ih]
          congr 1
          rw [map_mul, RatFunc.substZPow_C, RatFunc.substZPow_zpow_X hu]
          dsimp [fac]
          rw [zPowG_add, zpow_add₀ hX]
          have hC1 : RatFunc.C (p.2.2 * zPowG χ p.2.1) * RatFunc.C (sgn * zPowG χ sm) =
              RatFunc.C (p.2.2 * sgn * (zPowG χ p.2.1 * zPowG χ sm)) := by
            rw [← map_mul]; congr 1; ring
          linear_combination ((RatFunc.X : K⟮X⟯) ^ (p.1 * u) * (RatFunc.X : K⟮X⟯) ^ sr) * hC1
      have hden_neg : φ (st.denRatFunc χ) * fac = (st.keyChild u).denRatFunc χ := by
        let g : Fin st.m → K⟮X⟯ := fun j ↦ (-1 : K⟮X⟯) * RatFunc.C (zPowG χ (-st.exp j)) *
          (RatFunc.X : K⟮X⟯) ^ (st.deg j * u.natAbs : ℤ)
        have hfac_prod : fac = ∏ j ∈ Finset.univ.erase st.s, g j := by
          dsimp [fac, g, sgn, sm, sr]
          rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
            ← zpow_sum_finset _ _ hX, zPowG_neg, zPowG_sum, ← Finset.prod_inv_distrib, map_mul,
            map_pow, map_neg, map_one, ← map_prod]
          congr 1; congr 1; congr 1
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [zPowG_neg]
        rw [CTState.denRatFunc_def, CTState.denRatFunc_def, CTState.keyChild_s, hfac_prod, map_prod,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjs := (Finset.mem_erase.mp hj).1
        have hz_cast : (st.deg j : ℤ) * (u.natAbs : ℤ) = ((st.deg j * u.natAbs : ℕ) : ℤ) := rfl
        have hu_eq : u = -((u.natAbs : ℕ) : ℤ) := by omega
        simp only [CTState.keyChild_exp, CTState.keyChild_deg, hjs, ↓reduceIte, hu_neg]
        rw [map_sub, map_one, map_mul, RatFunc.substZPow_C,
          show (RatFunc.X : K⟮X⟯) ^ st.deg j = (RatFunc.X : K⟮X⟯) ^ (st.deg j : ℤ) by simp,
          RatFunc.substZPow_zpow_X hu,
          show (st.deg j : ℤ) * u = -(st.deg j * u.natAbs : ℤ) by
            (conv_lhs => rw [hu_eq]); ring, zpow_neg, hz_cast, zpow_natCast]
        set xp := (RatFunc.X : K⟮X⟯) ^ (st.deg j * u.natAbs)
        set zp := RatFunc.C (zPowG χ (st.exp j))
        set zm := RatFunc.C (zPowG χ (-st.exp j))
        have hzz : zp * zm = 1 := by
          dsimp [zp, zm]; rw [← map_mul, zPowG_neg, mul_inv_cancel₀ (zPowG_ne_zero χ _), map_one]
        have hxx : xp * xp⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ hX)
        dsimp [g]
        rw [hz_cast, zpow_natCast, show (1 - zp * xp⁻¹) * ((-1 : K⟮X⟯) * zm * xp) =
          (-1) * zm * xp + (zp * zm) * (xp * xp⁻¹) by ring, hzz, hxx]
        ring
      rw [map_div₀, ← mul_div_mul_right _ _ hfac, hnum_neg, hden_neg]
    · push Not at hu_neg
      have hnum_pos : φ (st.numRatFunc χ) = (st.keyChild u).numRatFunc χ := by
        rw [CTState.numRatFunc_def, CTState.numRatFunc_def, CTState.keyChild_num,
          ite_eq_right (not_lt.mpr hu_neg)]
        induction st.num with
        | nil => simp
        | cons p ps ih =>
          simp only [List.map_cons, List.sum_cons, map_add, ih]
          congr 1
          rw [map_mul, RatFunc.substZPow_C, RatFunc.substZPow_zpow_X hu]
      have hden_pos : φ (st.denRatFunc χ) = (st.keyChild u).denRatFunc χ := by
        rw [CTState.denRatFunc_def, CTState.denRatFunc_def, CTState.keyChild_s, map_prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjs := (Finset.mem_erase.mp hj).1
        simp only [CTState.keyChild_exp, CTState.keyChild_deg, hjs, ↓reduceIte,
          ite_eq_right (not_lt.mpr hu_neg)]
        rw [map_sub, map_one, map_mul, RatFunc.substZPow_C,
          show (RatFunc.X : K⟮X⟯) ^ st.deg j = (RatFunc.X : K⟮X⟯) ^ (st.deg j : ℤ) by simp,
          RatFunc.substZPow_zpow_X hu, ← zpow_natCast]
        congr 2
        push_cast
        rw [abs_of_nonneg hu_neg]
      rw [map_div₀, hnum_pos, hden_pos]
  rw [CTState.generalCT_def, CTState.generalCT_def, hkt, hφ_rat]
  simp only [CTState.keyChild_s, CTState.keyChild_deg, ↓reduceIte, CTState.keyChild_coeff]

end SoundnessHelpers

private lemma list_map_finRange_sum {M : Type*} [AddCommMonoid M] (n : ℕ) (f : Fin n → M) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.finRange_succ, List.map_cons, List.sum_cons, Fin.sum_univ_succ]; simp [ih]

/-- Unconditional soundness of any valid `ReductionTree`: the sum of evaluated rational-function
leaves equals `st.generalCT χ` whenever `zPowG χ` is injective at `0`. -/
theorem reductionTree_sound {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (hχ : ∀ v : Fin d → ℚ, zPowG χ v = 1 → v = 0)
    {st : CTState K d} {t : ReductionTree K d} (ht : t.Valid χ st) :
    t.evalLeaves χ = st.generalCT χ := by
  induction ht with
  | leafBase hdeg hlin h =>
    rename_i st_leaf
    simp only [ReductionTree.evalLeaves_leafBase]
    rcases h with h1 | hm
    · exact baseLeaf_sound_deg_one χ hχ _ hdeg hlin h1
    · by_cases h1 : st_leaf.deg st_leaf.s = 1
      · exact baseLeaf_sound_deg_one χ hχ _ hdeg hlin h1
      · exact baseLeaf_sound_m_one χ _ hdeg hm h1
  | reduceStepZero hm hdeg hlin hactive hchild ih =>
    simp only [ReductionTree.evalLeaves_reduceStep, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [ih, reduceZeroState_sound χ hχ _ hdeg hlin hactive]
  | reduceStepBranch hm hdeg hlin hactive hlen hchildren ih =>
    rename_i st_b children
    simp only [ReductionTree.evalLeaves_reduceStep]
    have hmap : children.map (ReductionTree.evalLeaves χ) =
        (List.finRange st_b.reduceActiveList.length).map fun i ↦
          (st_b.reduceChild χ i).generalCT χ :=
      List.ext_get (by simp [hlen]) fun k _ hk2 ↦ by simp [ih ⟨k, by simpa using hk2⟩]
    rw [hmap, list_map_finRange_sum, reduceBranch_sound χ hχ _ hdeg hlin hactive]
  | keyStep hdeg hlin hu hcop hchild ih =>
    simp only [ReductionTree.evalLeaves_keyStep]
    rw [ih, keyChild_sound χ hχ _ hdeg hlin hu hcop]

end Papers.arxiv_2406_18955
