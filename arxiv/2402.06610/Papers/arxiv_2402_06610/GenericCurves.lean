module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_06610.Defs
public import Papers.arxiv_2402_06610.Equivariantization

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Roots

/-!
# Generic Curves, Regular Polynomial Vectors, and Matrix Completions

Formalization of the Section 2 restriction proposition (`all-act` on `GenericCurve`) and the
Section 3.1 reduction (`subs-eamf`) of Hong and Kogan (`arXiv:2402.06610v2`):

- `prop_allAct_genericCurve`: `SA_n(K) × K` restricts to generic polynomial curves.
- `vecGcd_eq_one_iff_vecEvalAlg_ne_zero`: `vecGcd v = 1` iff `v` has no common root in
  `AlgebraicClosure K`.
- `one_lt_of_isGenericCurve`, `one_lt_of_isRegularPolyVec`: dimension lower bound `1 < n`.
- `lem_tv`: differentiation sends generic curves to regular polynomial vectors (`lem-tv`).
- `polyAntideriv`, `vecAntideriv`, `vecDeriv_vecAntideriv`, `prop_diff`: termwise polynomial
  antiderivative and surjectivity plus translation invariance of differentiation (`prop-diff`).
- `lsActMat_col`, `det_lsActMat`, `curveDeriv_allActCurve`: matrix-completion and moving-frame
  compatibility lemmas (`lem-mc`, `thm-trivial` helpers).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), Proposition after `\label{all-act}`
and Section 3.1 (`\label{lem-tv}`, `\label{def-regpv}`, `\label{prop-diff}`).

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section CharZeroPolyHelpers

variable {K : Type*} [Field K]

private lemma eq_C_of_derivative_eq_zero_charZero [CharZero K] {p : K[X]}
    (hp : p.derivative = 0) : p = C (p.coeff 0) := by
  ext k
  cases k with
  | zero => simp
  | succ k =>
    have hcoeff : p.coeff (k + 1) * ((k + 1 : ℕ) : K) = 0 := by
      have hc := congrArg (fun q : K[X] ↦ q.coeff k) hp
      simpa [Polynomial.coeff_derivative] using hc
    have hne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hz : p.coeff (k + 1) = 0 := (mul_eq_zero.mp hcoeff).resolve_right hne
    rw [hz, Polynomial.coeff_C_succ]

private lemma natDegree_derivative_charZero [CharZero K] (p : K[X]) :
    p.derivative.natDegree = p.natDegree - 1 := by
  refine le_antisymm (Polynomial.natDegree_derivative_le p) ?_
  by_cases hp : p.natDegree = 0
  · rw [hp]
    exact Nat.zero_le _
  · have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hp
    have hpos : 1 ≤ p.natDegree := Nat.one_le_iff_ne_zero.mpr hp
    have hcoeff : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative]
      have hsucc : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel hpos
      have hcast : ((p.natDegree - 1 : ℕ) : K) + 1 = (p.natDegree : K) := by
        norm_cast
      rw [hsucc, hcast]
      refine mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hp0) ?_
      exact Nat.cast_ne_zero.mpr hp
    exact Polynomial.le_natDegree_of_ne_zero hcoeff

private lemma vecDeg_vecDeriv_charZero [CharZero K] {n : ℕ} (c : Fin n → K[X]) :
    vecDeg (vecDeriv c) = vecDeg c - 1 := by
  refine le_antisymm ?_ ?_
  · rw [vecDeg_le_iff]
    intro i
    rw [vecDeriv_apply, natDegree_derivative_charZero]
    exact Nat.sub_le_sub_right (natDegree_le_vecDeg c i) 1
  · by_cases hn : n = 0
    · subst hn
      simp only [vecDeg_def, Finset.univ_eq_empty, Finset.sup_empty]
      exact Nat.zero_le _
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n))
        Finset.univ_nonempty (fun j ↦ (c j).natDegree)
      have hdeg : vecDeg c = (c i).natDegree := by
        rw [vecDeg_def]
        exact hi
      rw [hdeg, ← natDegree_derivative_charZero (c i), ← vecDeriv_apply]
      exact natDegree_le_vecDeg (vecDeriv c) i

end CharZeroPolyHelpers

section GenericCurvesAndRegularVecs

variable {K : Type*} [Field K]

/-- Action `allActVec` of `SA_n(K) × K` on `K[t]^n` restricts to generic polynomial curves. -/
theorem prop_allAct_genericCurve {n : ℕ}
    (g : SpecialAffineGroup K n × Multiplicative K) (c : GenericCurve K n) :
    IsGenericCurve (allActVec g c.1) :=
  isGenericCurve_allActVec g c.2

/-- `vecGcd v = 1` if and only if `v(t) ≠ 0` for all `t ∈ AlgebraicClosure K`. -/
theorem vecGcd_eq_one_iff_vecEvalAlg_ne_zero {n : ℕ} (v : Fin n → K[X]) :
    vecGcd v = 1 ↔ ∀ t : AlgebraicClosure K, vecEvalAlg v t ≠ 0 := by
  constructor
  · intro hgcd t ht
    have htop : Ideal.span (Set.range v) = ⊤ := (vecGcd_eq_one_iff_span_eq_top v).mp hgcd
    let ev := Polynomial.eval₂RingHom (algebraMap K (AlgebraicClosure K)) t
    have hle : Ideal.span (Set.range v) ≤ RingHom.ker ev := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      have hi := congrFun ht i
      simpa [ev, vecEvalAlg_apply] using hi
    have h1 : (1 : K[X]) ∈ RingHom.ker ev := hle (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  · intro hne
    have hv0 : v ≠ 0 := by
      intro hv
      have hz : vecEvalAlg v 0 = 0 := by
        ext i
        simp [vecEvalAlg_apply, hv]
      exact hne 0 hz
    have hm : (vecGcd v).Monic := vecGcd_monic_of_ne_zero hv0
    by_contra hg1
    have hdeg_ne : (vecGcd v).natDegree ≠ 0 := fun h0 ↦
      hg1 (Polynomial.eq_one_of_monic_natDegree_zero hm h0)
    let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    let gAlg : (AlgebraicClosure K)[X] := (vecGcd v).map f
    have hdegAlg : gAlg.degree ≠ 0 := by
      intro h0
      have hn0 : gAlg.natDegree = 0 := Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le
      rw [hm.natDegree_map f] at hn0
      exact hdeg_ne hn0
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root gAlg hdegAlg
    have hev : (vecGcd v).eval₂ f t = 0 := by rwa [← Polynomial.eval_map]
    refine hne t ?_
    ext i
    rcases vecGcd_dvd v i with ⟨q, hq⟩
    rw [vecEvalAlg_apply, hq, Polynomial.eval₂_mul, hev, zero_mul, Pi.zero_apply]

private lemma natDegree_eq_zero_of_vecGcd_fin1 (v : Fin 1 → K[X]) (hv : vecGcd v = 1) :
    (v 0).natDegree = 0 := by
  have htop : Ideal.span (Set.range v) = ⊤ := (vecGcd_eq_one_iff_span_eq_top v).mp hv
  have hdvd : v 0 ∣ 1 := by
    have hle_span : Ideal.span (Set.range v) ≤ Ideal.span ({v 0} : Set K[X]) := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      rw [Fin.eq_zero i]
      exact Ideal.subset_span rfl
    rw [htop, top_le_iff, Ideal.eq_top_iff_one] at hle_span
    exact Ideal.mem_span_singleton.mp hle_span
  rcases hdvd with ⟨q, hq⟩
  have hv0 : v 0 ≠ 0 := fun h ↦ by
    rw [h, zero_mul] at hq
    exact one_ne_zero hq
  have hq0 : q ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hq
    exact one_ne_zero hq
  have hsum := Polynomial.natDegree_mul hv0 hq0
  rw [← hq, Polynomial.natDegree_one] at hsum
  omega

/-- Any generic polynomial curve over a characteristic-zero field lies in dimension `n > 1`. -/
theorem one_lt_of_isGenericCurve [CharZero K] {n : ℕ} {c : Fin n → K[X]}
    (hc : IsGenericCurve c) : 1 < n := by
  rw [isGenericCurve_def] at hc
  by_contra hn
  have hle : n ≤ 1 := Nat.le_of_not_lt hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · exact hc.1 0 (funext fun i ↦ i.elim0)
  · have hgcd : vecGcd (vecDeriv c) = 1 :=
      (vecGcd_eq_one_iff_vecEvalAlg_ne_zero (vecDeriv c)).mpr hc.1
    have hdeg_deriv : (vecDeriv c 0).natDegree = 0 :=
      natDegree_eq_zero_of_vecGcd_fin1 (vecDeriv c) hgcd
    have hdeg_c : 1 < (c 0).natDegree := by
      by_contra hc0
      have hc0_le : (c 0).natDegree ≤ 1 := Nat.le_of_not_lt hc0
      have hvec_le : vecDeg c ≤ 1 :=
        vecDeg_le_iff.mpr fun i ↦ by rw [Fin.eq_zero i]; exact hc0_le
      have hgt := hc.2.2
      omega
    rw [vecDeriv_apply, natDegree_derivative_charZero] at hdeg_deriv
    omega

/-- Any regular polynomial vector over a field lies in dimension `n > 1`. -/
theorem one_lt_of_isRegularPolyVec {n : ℕ} {v : Fin n → K[X]} (hv : IsRegularPolyVec v) :
    1 < n := by
  rw [isRegularPolyVec_def] at hv
  by_contra hn
  have hle : n ≤ 1 := Nat.le_of_not_lt hn
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with rfl | rfl
  · have hv0 : v = 0 := funext fun i ↦ i.elim0
    have hgcd0 : vecGcd v = 0 := (vecGcd_eq_zero_iff v).mpr hv0
    exact zero_ne_one (hgcd0.symm.trans hv.1)
  · have hdeg0 : (v 0).natDegree = 0 := natDegree_eq_zero_of_vecGcd_fin1 v hv.1
    have hvec0 : vecDeg v ≤ 0 :=
      vecDeg_le_iff.mpr fun i ↦ by rw [Fin.eq_zero i, hdeg0]
    have hge1 := hv.2.2
    omega

/-- Part 1 of `lem-tv`: the derivative of a generic curve has `vecGcd = 1`. -/
lemma vecGcd_vecDeriv_eq_one {n : ℕ} {c : Fin n → K[X]} (hc : IsGenericCurve c) :
    vecGcd (vecDeriv c) = 1 := by
  rw [isGenericCurve_def] at hc
  exact (vecGcd_eq_one_iff_vecEvalAlg_ne_zero (vecDeriv c)).mpr hc.1

/-- Part 2 of `lem-tv`: the components of the derivative of a generic curve are `K`-linearly
independent. -/
lemma linearIndependent_vecDeriv [CharZero K] {n : ℕ} {c : Fin n → K[X]}
    (hc : IsGenericCurve c) : LinearIndependent K (vecDeriv c) := by
  rw [isGenericCurve_def] at hc
  rw [Fintype.linearIndependent_iff]
  intro α hα i
  let p : K[X] := ∑ j : Fin n, C (α j) * c j
  have hderiv : p.derivative = 0 := by
    calc
      p.derivative = ∑ j : Fin n, (C (α j) * c j).derivative := by
            simp only [p, map_sum]
      _ = ∑ j : Fin n, α j • vecDeriv c j := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Polynomial.derivative_C_mul, Polynomial.smul_eq_C_mul, vecDeriv_apply]
      _ = 0 := hα
  let c₀ : K := p.coeff 0
  have hpC : p = C c₀ := eq_C_of_derivative_eq_zero_charZero hderiv
  let L : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x ↦ ∑ j : Fin n, α j * x j
      map_add' := fun x y ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring }
  have hL_const : ∀ t : K, L (vecEval c t) = c₀ := by
    intro t
    let ev := Polynomial.evalRingHom t
    have hev : ev p = ev (C c₀) := congrArg ev hpC
    simp only [p, ev, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C] at hev
    simpa [L, vecEval_apply] using hev
  let S : AffineSubspace K (Fin n → K) := AffineSubspace.mk' (vecEval c 0) (LinearMap.ker L)
  have hS : ∀ t : K, vecEval c t ∈ S := by
    intro t
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hL_const t, hL_const 0,
      sub_self]
  have htop : S = ⊤ := hc.2.1 S hS
  have hker : LinearMap.ker L = ⊤ := by
    calc
      LinearMap.ker L = S.direction := (AffineSubspace.direction_mk' _ _).symm
      _ = (⊤ : AffineSubspace K (Fin n → K)).direction := by rw [htop]
      _ = ⊤ := AffineSubspace.direction_top _ _ _
  have hmem : Pi.single i (1 : K) ∈ LinearMap.ker L := hker ▸ Submodule.mem_top
  rw [LinearMap.mem_ker] at hmem
  have hsingle : L (Pi.single i (1 : K)) = α i := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact hsingle.symm.trans hmem

/-- Part 3 of `lem-tv`: `vecDeg (vecDeriv c) ≥ n` for any generic polynomial curve `c`. -/
lemma le_vecDeg_vecDeriv [CharZero K] {n : ℕ} {c : Fin n → K[X]} (hc : IsGenericCurve c) :
    n ≤ vecDeg (vecDeriv c) := by
  rw [isGenericCurve_def] at hc
  rw [vecDeg_vecDeriv_charZero]
  have hgt := hc.2.2
  omega

/-- Tangents to generic polynomial curves are regular polynomial vectors (`lem-tv`). -/
theorem lem_tv [CharZero K] {n : ℕ} {c : Fin n → K[X]} (hc : IsGenericCurve c) :
    IsRegularPolyVec (vecDeriv c) := by
  rw [isRegularPolyVec_def]
  exact ⟨vecGcd_vecDeriv_eq_one hc, linearIndependent_vecDeriv hc, le_vecDeg_vecDeriv hc⟩

end GenericCurvesAndRegularVecs

section AntiderivativeAndPropDiff

variable {K : Type*} [Field K]

/-- Termwise formal polynomial antiderivative with zero constant term. -/
def polyAntideriv (p : K[X]) : K[X] :=
  ∑ k ∈ p.support, monomial (k + 1) ((k + 1 : K)⁻¹ * p.coeff k)

theorem polyAntideriv_def (p : K[X]) :
    polyAntideriv p = ∑ k ∈ p.support, monomial (k + 1) ((k + 1 : K)⁻¹ * p.coeff k) := by
  unfold polyAntideriv
  rfl

@[simp]
lemma coeff_polyAntideriv_zero (p : K[X]) : (polyAntideriv p).coeff 0 = 0 := by
  rw [polyAntideriv_def, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  simp

@[simp]
lemma coeff_polyAntideriv_succ (p : K[X]) (k : ℕ) :
    (polyAntideriv p).coeff (k + 1) = (k + 1 : K)⁻¹ * p.coeff k := by
  rw [polyAntideriv_def, Polynomial.finsetSum_coeff]
  by_cases hk : k ∈ p.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [Polynomial.coeff_monomial, hjk]
    · intro h
      exact absurd hk h
  · rw [Polynomial.notMem_support_iff.mp hk, mul_zero]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjk : j ≠ k := fun h ↦ hk (h ▸ hj)
    simp [Polynomial.coeff_monomial, hjk]

@[simp]
lemma eval_zero_polyAntideriv (p : K[X]) : (polyAntideriv p).eval 0 = 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_polyAntideriv_zero]

lemma derivative_polyAntideriv [CharZero K] (p : K[X]) :
    (polyAntideriv p).derivative = p := by
  ext k
  rw [Polynomial.coeff_derivative, coeff_polyAntideriv_succ]
  have hne : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  push_cast at hne ⊢
  rw [mul_comm ((k + 1 : K)⁻¹), mul_assoc, inv_mul_cancel₀ hne, mul_one]

lemma natDegree_polyAntideriv [CharZero K] {p : K[X]} (hp : p ≠ 0) :
    (polyAntideriv p).natDegree = p.natDegree + 1 := by
  have h1 : 1 ≤ (polyAntideriv p).natDegree := by
    by_contra hlt
    have h0 : (polyAntideriv p).natDegree = 0 := by omega
    have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
    have hdrv : (polyAntideriv p).derivative = 0 := by
      rw [hC, Polynomial.derivative_C]
    rw [derivative_polyAntideriv] at hdrv
    exact hp hdrv
  have hdrv := natDegree_derivative_charZero (polyAntideriv p)
  rw [derivative_polyAntideriv] at hdrv
  omega

/-- Termwise polynomial antiderivative of a vector `v ∈ K[t]^n` vanishing at `t = 0`. -/
def vecAntideriv {n : ℕ} (v : Fin n → K[X]) : Fin n → K[X] :=
  fun i ↦ polyAntideriv (v i)

@[simp]
lemma vecAntideriv_apply {n : ℕ} (v : Fin n → K[X]) (i : Fin n) :
    vecAntideriv v i = polyAntideriv (v i) := by
  unfold vecAntideriv
  rfl

lemma vecDeriv_vecAntideriv [CharZero K] {n : ℕ} (v : Fin n → K[X]) :
    vecDeriv (vecAntideriv v) = v := by
  ext i
  simp only [vecDeriv_apply, vecAntideriv_apply, derivative_polyAntideriv]

lemma vecEval_vecAntideriv_zero {n : ℕ} (v : Fin n → K[X]) :
    vecEval (vecAntideriv v) 0 = 0 := by
  ext i
  simp only [vecEval_apply, vecAntideriv_apply, eval_zero_polyAntideriv, Pi.zero_apply]

lemma vecDeg_vecAntideriv [CharZero K] {n : ℕ} {v : Fin n → K[X]} (hv : v ≠ 0) :
    vecDeg (vecAntideriv v) = vecDeg v + 1 := by
  have hv_ex : ∃ i : Fin n, v i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv (funext hall)
  rcases hv_ex with ⟨i₀, hi₀⟩
  have h1 : 1 ≤ vecDeg (vecAntideriv v) := by
    have hdeg_i₀ : 1 ≤ (vecAntideriv v i₀).natDegree := by
      rw [vecAntideriv_apply, natDegree_polyAntideriv hi₀]
      omega
    exact le_trans hdeg_i₀ (natDegree_le_vecDeg (vecAntideriv v) i₀)
  have hdrv : vecDeg v = vecDeg (vecAntideriv v) - 1 := by
    calc
      vecDeg v = vecDeg (vecDeriv (vecAntideriv v)) := by rw [vecDeriv_vecAntideriv]
      _ = vecDeg (vecAntideriv v) - 1 := vecDeg_vecDeriv_charZero (vecAntideriv v)
  omega

/-- The antiderivative of a regular polynomial vector is a generic polynomial curve. -/
lemma isGenericCurve_vecAntideriv [CharZero K] {n : ℕ} {v : Fin n → K[X]}
    (hv : IsRegularPolyVec v) : IsGenericCurve (vecAntideriv v) := by
  rw [isRegularPolyVec_def] at hv
  rw [isGenericCurve_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [vecDeriv_vecAntideriv]
    exact (vecGcd_eq_one_iff_vecEvalAlg_ne_zero v).mp hv.1
  · intro S hS
    by_contra hne
    have h0_mem : (0 : Fin n → K) ∈ S := by
      rw [← vecEval_vecAntideriv_zero v]
      exact hS 0
    have hdir_lt : S.direction < ⊤ := by
      rw [lt_top_iff_ne_top]
      intro hdir_top
      apply hne
      rw [eq_top_iff]
      intro x _
      have hmem_dir : x -ᵥ (0 : Fin n → K) ∈ S.direction := by
        rw [hdir_top]
        exact Submodule.mem_top
      simpa using (AffineSubspace.vadd_mem_iff_mem_direction _ h0_mem).mpr hmem_dir
    obtain ⟨α, hα_ne, hα_ker⟩ := Submodule.exists_le_ker_of_lt_top S.direction hdir_lt
    let p : K[X] := ∑ i : Fin n, C (α (Pi.single i (1 : K))) * vecAntideriv v i
    have hp_eval : ∀ t : K, p.eval t = 0 := by
      intro t
      have ht_dir : vecEval (vecAntideriv v) t ∈ S.direction := by
        have hsub := AffineSubspace.vsub_mem_direction (hS t) h0_mem
        simpa [vsub_eq_sub] using hsub
      have hα_t : α (vecEval (vecAntideriv v) t) = 0 := hα_ker ht_dir
      have hvec_decomp : vecEval (vecAntideriv v) t =
          ∑ i : Fin n, (vecAntideriv v i).eval t • Pi.single i (1 : K) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply, vecEval_apply]
      let ev := Polynomial.evalRingHom t
      calc
        p.eval t = ev p := rfl
        _ = ∑ i : Fin n, α (Pi.single i (1 : K)) * (vecAntideriv v i).eval t := by
              simp only [p, ev, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
        _ = ∑ i : Fin n, (vecAntideriv v i).eval t * α (Pi.single i (1 : K)) := by
              refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        _ = α (vecEval (vecAntideriv v) t) := by
              rw [hvec_decomp, map_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [map_smul, smul_eq_mul]
        _ = 0 := hα_t
    have hp0 : p = 0 := by
      apply Polynomial.eq_zero_of_infinite_isRoot p
      have huniv : {t : K | p.IsRoot t} = Set.univ := by
        ext t
        exact ⟨fun _ ↦ Set.mem_univ t, fun _ ↦ hp_eval t⟩
      rw [huniv]
      exact Set.infinite_univ
    have hp_deriv : p.derivative = ∑ i : Fin n, α (Pi.single i (1 : K)) • v i := by
      calc
        p.derivative =
            ∑ i : Fin n, (C (α (Pi.single i (1 : K))) * vecAntideriv v i).derivative := by
              simp only [p, map_sum]
        _ = ∑ i : Fin n, α (Pi.single i (1 : K)) • v i := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Polynomial.derivative_C_mul, Polynomial.smul_eq_C_mul]
              have hdrv := congrFun (vecDeriv_vecAntideriv v) i
              rw [vecDeriv_apply] at hdrv
              rw [hdrv]
    have hlin : ∑ i : Fin n, α (Pi.single i (1 : K)) • v i = 0 := by
      rw [← hp_deriv, hp0, Polynomial.derivative_zero]
    have hcoeff0 : ∀ i : Fin n, α (Pi.single i (1 : K)) = 0 :=
      (Fintype.linearIndependent_iff.mp hv.2.1) _ hlin
    apply hα_ne
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = ∑ i : Fin n, x i • Pi.single i (1 : K) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp [map_sum, map_smul, hcoeff0]
  · have hv0 : v ≠ 0 := by
      intro hvz
      have hgcd0 : vecGcd v = 0 := (vecGcd_eq_zero_iff v).mpr hvz
      exact zero_ne_one (hgcd0.symm.trans hv.1)
    rw [vecDeg_vecAntideriv hv0]
    have hge := hv.2.2
    omega

/-- Differentiation map `c ↦ c'` from `GenericCurve K n` to `RegularPolyVec K n`. -/
def curveDeriv [CharZero K] {n : ℕ} (c : GenericCurve K n) : RegularPolyVec K n :=
  ⟨vecDeriv c.1, lem_tv c.2⟩

@[simp]
lemma curveDeriv_coe [CharZero K] {n : ℕ} (c : GenericCurve K n) :
    (curveDeriv c).1 = vecDeriv c.1 := by
  unfold curveDeriv
  rfl

lemma vecDeriv_transActVec {n : ℕ} (a : Multiplicative (Fin n → K)) (c : Fin n → K[X]) :
    vecDeriv (transActVec a c) = vecDeriv c := by
  ext i
  simp only [vecDeriv_apply, transActVec_apply, Polynomial.derivative_add,
    Polynomial.derivative_C, add_zero]

lemma curveDeriv_surjective [CharZero K] {n : ℕ} :
    Function.Surjective (curveDeriv (K := K) (n := n)) := by
  intro v
  refine ⟨⟨vecAntideriv v.1, isGenericCurve_vecAntideriv v.2⟩, ?_⟩
  exact Subtype.ext (vecDeriv_vecAntideriv v.1)

/-- Differentiation `c ↦ c'` maps `GenericCurve K n` surjectively onto `RegularPolyVec K n` and
is invariant under ambient translations (`prop-diff`). -/
theorem prop_diff [CharZero K] {n : ℕ} :
    Function.Surjective (curveDeriv (K := K) (n := n)) ∧
      (∀ (a : Multiplicative (Fin n → K)) (c : GenericCurve K n),
        vecDeriv (transActVec a c.1) = vecDeriv c.1) :=
  ⟨curveDeriv_surjective, fun a c ↦ vecDeriv_transActVec a c.1⟩

end AntiderivativeAndPropDiff

section MatrixCompletionHelpers

variable {K : Type*} [Field K]

lemma lsActMat_col {n l : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (W : Matrix (Fin n) (Fin l) K[X]) (j : Fin l) :
    (fun i ↦ lsActMat g W i j) = lsActVec g (fun i ↦ W i j) := by
  rcases g with ⟨L, s⟩
  ext i
  simp only [lsActMat_apply, slActMat_apply, shiftActMat_apply, lsActVec_apply, slActVec_apply,
    shiftActVec_apply]

lemma det_lsActMat {n : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    (W : Matrix (Fin n) (Fin n) K[X]) :
    (lsActMat g W).det = shiftPoly (Multiplicative.toAdd g.2) W.det := by
  rcases g with ⟨L, s⟩
  have hmat : lsActMat (L, s) W =
      (L.1.map C) * W.map (shiftPoly (Multiplicative.toAdd s)) := by
    ext i j
    simp only [lsActMat_apply, slActMat_apply, shiftActMat_apply, Matrix.mul_apply,
      Matrix.map_apply]
  rw [hmat, Matrix.det_mul]
  have hL : (L.1.map C).det = 1 := by
    change (C.mapMatrix L.1).det = 1
    rw [← RingHom.map_det, L.2, map_one]
  have hW : (W.map (shiftPoly (Multiplicative.toAdd s))).det =
      shiftPoly (Multiplicative.toAdd s) W.det := by
    let φ : K[X] →+* K[X] :=
      { toFun := shiftPoly (Multiplicative.toAdd s)
        map_one' := by simp [shiftPoly_apply]
        map_mul' := fun p q ↦ by simp [shiftPoly_apply, Polynomial.mul_comp]
        map_add' := fun p q ↦ by simp [shiftPoly_apply, Polynomial.add_comp]
        map_zero' := by simp [shiftPoly_apply] }
    change (φ.mapMatrix W).det = φ W.det
    exact (RingHom.map_det φ W).symm
  rw [hL, one_mul, hW]

lemma vecDeriv_slActVec {n : ℕ} (L : Matrix.SpecialLinearGroup (Fin n) K)
    (c : Fin n → K[X]) :
    vecDeriv (slActVec L c) = slActVec L (vecDeriv c) := by
  ext i
  simp only [vecDeriv_apply, slActVec_apply, map_sum, Polynomial.derivative_C_mul]

lemma vecDeriv_shiftActVec {n : ℕ} (s : Multiplicative K) (c : Fin n → K[X]) :
    vecDeriv (shiftActVec s c) = shiftActVec s (vecDeriv c) := by
  ext i
  simp only [vecDeriv_apply, shiftActVec_apply, derivative_shiftPoly]

lemma curveDeriv_allActCurve [CharZero K] {n : ℕ}
    (g : SpecialAffineGroup K n × Multiplicative K) (c : GenericCurve K n) :
    curveDeriv (allActCurve g c) = lsActReg (g.1.right, g.2) (curveDeriv c) := by
  ext i
  simp only [curveDeriv_coe, allActCurve_coe, allActVec_apply, saActVec_apply, lsActReg_coe,
    lsActVec_apply, vecDeriv_transActVec, vecDeriv_slActVec, vecDeriv_shiftActVec]

lemma isMovingFrame_iff_isMatrixCompletion {n : ℕ} [NeZero n]
    (c : Fin n → K[X]) (F : Matrix (Fin n) (Fin n) K[X]) :
    IsMovingFrame c F ↔ IsMatrixCompletion (vecDeriv c) F := by
  rw [isMovingFrame_def, isMatrixCompletion_def]

lemma isMinDegMovingFrame_iff_isMinDegMatrixCompletion {n : ℕ} [NeZero n]
    (c : Fin n → K[X]) (F : Matrix (Fin n) (Fin n) K[X]) :
    IsMinDegMovingFrame c F ↔ IsMinDegMatrixCompletion (vecDeriv c) F := by
  rw [isMinDegMovingFrame_def, isMinDegMatrixCompletion_def]
  simp only [isMovingFrame_iff_isMatrixCompletion]

lemma isMatrixCompletion_lsActMat {n : ℕ} [NeZero n]
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K)
    {v : RegularPolyVec K n} {W : Matrix (Fin n) (Fin n) K[X]}
    (hW : IsMatrixCompletion (lsActReg g⁻¹ v).1 W) :
    IsMatrixCompletion v.1 (lsActMat g W) := by
  rw [isMatrixCompletion_def] at hW ⊢
  refine ⟨fun i ↦ ?_, ?_⟩
  · have hcol : (fun k ↦ lsActMat g W k 0) = lsActVec g (fun k ↦ W k 0) :=
      lsActMat_col g W 0
    have hfirst : (fun k ↦ W k 0) = lsActVec g⁻¹ v.1 := by
      funext k
      rw [hW.1 k, lsActReg_coe]
    have hres := hcol.trans (by rw [hfirst, isGroupAction_lsActVec.mul_inv_cancel])
    exact congrFun hres i
  · rw [det_lsActMat g W, hW.2]
    simp [shiftPoly_apply]

/-- Conjugating a matrix-completion map by `(L, s) ∈ SL_n(K) × K` yields a matrix-completion map
(`lem-mc`, `eq-act-mc`). -/
theorem lem_mc {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMatrixCompletionMap M)
    (g : Matrix.SpecialLinearGroup (Fin n) K × Multiplicative K) :
    IsMatrixCompletionMap (fun v ↦ lsActMat g (M (lsActReg g⁻¹ v))) := by
  rw [isMatrixCompletionMap_def] at hM ⊢
  intro v
  exact isMatrixCompletion_lsActMat g (hM (lsActReg g⁻¹ v))

/-- Lifting a matrix-completion map `M` along differentiation `c ↦ c'` produces a moving frame map
that preserves minimal degree and lifts `SL_n(K) × K`-equivariance to equi-affineness
(`thm-trivial`). -/
theorem thm_trivial [CharZero K] {n : ℕ} [NeZero n]
    (M : RegularPolyVec K n → Matrix (Fin n) (Fin n) K[X])
    (hM : IsMatrixCompletionMap M) :
    IsMovingFrameMap (fun c : GenericCurve K n ↦ M (curveDeriv c)) ∧
    (IsMinDegMatrixCompletionMap M →
      IsMinDegMovingFrameMap (fun c : GenericCurve K n ↦ M (curveDeriv c))) ∧
    (IsEquivariantMatrixCompletionMap M →
      IsEquiAffineMovingFrameMap (fun c : GenericCurve K n ↦ M (curveDeriv c))) := by
  rw [isMatrixCompletionMap_def] at hM
  refine ⟨?_, ?_, ?_⟩
  · rw [isMovingFrameMap_def]
    intro c
    rw [isMovingFrame_iff_isMatrixCompletion]
    exact hM (curveDeriv c)
  · intro hmin
    rw [isMinDegMatrixCompletionMap_def] at hmin
    rw [isMinDegMovingFrameMap_def]
    intro c
    rw [isMinDegMovingFrame_iff_isMinDegMatrixCompletion]
    exact hmin (curveDeriv c)
  · intro heqv
    rw [isEquivariantMatrixCompletionMap_def] at heqv
    rw [isEquiAffineMovingFrameMap_def]
    refine ⟨?_, ?_, ?_⟩
    · rw [isMovingFrameMap_def]
      intro c
      rw [isMovingFrame_iff_isMatrixCompletion]
      exact hM (curveDeriv c)
    · intro c L a
      have hderiv := curveDeriv_allActCurve (⟨a, L⟩, (1 : Multiplicative K)) c
      rw [hderiv, (isEquivariant_def _ _ _).mp heqv.2 (L, 1) (curveDeriv c), lsActMat_apply,
        isGroupAction_shiftActMat.one]
    · intro c s
      have hderiv := curveDeriv_allActCurve ((1 : SpecialAffineGroup K n), s) c
      rw [hderiv, SemidirectProduct.one_right,
        (isEquivariant_def _ _ _).mp heqv.2 (1, s) (curveDeriv c), lsActMat_apply,
        isGroupAction_slActMat.one]

end MatrixCompletionHelpers

end

end Papers.arxiv_2402_06610
