module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Pérez-Salinas, Mahtab Yaghubi Rad,
   Alice Barthe, Vedran Dunjko, "Universal approximation of continuous functions with minimal
   quantum circuits", arXiv:2411.19152, https://arxiv.org/abs/2411.19152, DOI:
   https://doi.org/10.1103/t49h-jmty. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19152.Defs
public import Papers.arxiv_2411_19152.MultiQubit
public import Papers.arxiv_2411_19152.SingleQubit
public import Papers.arxiv_2411_19152.OneGate
public import Papers.arxiv_2411_19152.TunableReuploading
public import Papers.arxiv_2411_19152.BernsteinCircuit
public import Papers.arxiv_2411_19152.CybenkoUAT
public import Papers.arxiv_2411_19152.GQSP
public import Papers.arxiv_2411_19152.FejerFourier
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Condensed Multi-Qubit Encoding (`th.multidimension2`) and Joint Non-Vacuity Witnesses

This module formalizes **Theorem A9** (`th.multidimension2`, `main.tex:950-1023`) of
`arXiv:2411.19152` together with unconditional joint non-vacuity witnesses for the main theorems:

- Counterexample at `m = 1`: `not_universal_condensed_one` proves that `condensedEncodingGate 1`
  cannot approximate `f(x) = x_0` on `[0, 1]` to uniform error `< 1 / 2`.
- Exact coordinate isolation `A_k(x)` (`m` queries) and `B_k(x)` (`m²` queries) for `m ≥ 2`, with
  exact pair phase cancellation at effective frequency `α_m = π (m + 1) / (2 m) ∈ (0, π)`.
- **Theorem A9** (`th.multidimension2`): exact `m(m + 1)/2 = O(m²)` depth-overhead embedding
  (`condensedMultiQubit_embeds_multiFixed`), monotonicity (`condensedMultiQubitFamily_mono`), and
  uniform universality on `Cube m = [0, 1]^m` for all `m ≥ 2`, both in `SU(m + 1)`
  (`universal_multidimension2`) and on `qubitCount (m + 1)` qubits
  (`universal_multidimension2_qubits`).
- Joint non-vacuity witnesses on non-degenerate complex targets
  (`nonvacuity_multivariate_universality`, `nonvacuity_univariate_and_gate_count`).
-/

public section

namespace Papers.arxiv_2411_19152

open Complex MeasureTheory
open scoped Matrix ComplexConjugate

/-! ### Condensed Multi-Qubit Families and `m = 1` Counterexample -/

/-- Set of output functions of depth-`L` multi-qubit circuits with `condensedEncodingGate m` in
`SU(m + 1)` (`eq.encoding_multidimension`, `main.tex:953`). -/
def condensedMultiQubitSet (m L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ) (lam : Fin m → ℝ),
    h = fun x : Cube m ↦
      circuitOutput (multiQubitCircuit (condensedEncodingGate m) L R R₀ lam x.1)}

/-- Monotone sequence of multi-qubit condensed-encoding output families at depths `(m + 1) * L`
(`th.multidimension2`, `main.tex:1017-1023`). -/
def condensedMultiQubitFamily (m L : ℕ) : Set (Cube m → ℂ) :=
  condensedMultiQubitSet m ((m + 1) * L)

/-- Characterization of membership in `condensedMultiQubitSet`. -/
theorem mem_condensedMultiQubitSet_iff {m L : ℕ} {h : Cube m → ℂ} :
    h ∈ condensedMultiQubitSet m L ↔
      ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)
        (R₀ : Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ) (lam : Fin m → ℝ),
        h = fun x : Cube m ↦
          circuitOutput (multiQubitCircuit (condensedEncodingGate m) L R R₀ lam x.1) := by
  rfl

/-- Characterization of membership in `condensedMultiQubitFamily`. -/
theorem mem_condensedMultiQubitFamily_iff {m L : ℕ} {h : Cube m → ℂ} :
    h ∈ condensedMultiQubitFamily m L ↔
      ∃ (R : Fin ((m + 1) * L) → Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)
        (R₀ : Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ) (lam : Fin m → ℝ),
        h = fun x : Cube m ↦
          circuitOutput (multiQubitCircuit (condensedEncodingGate m) ((m + 1) * L) R R₀ lam x.1) :=
  by rfl

/-- Counterexample to the literal `m = 1` case of **Theorem A9** (`th.multidimension2`,
`main.tex:1017-1023`): at `m = 1`, `condensedEncodingGate 1 x = rotZ (π x_0)`, so
`condensedEncodingGate 1 (1) = -1` and `condensedEncodingGate 1 (0) = 1`; hence every depth-`L`
circuit satisfies `h(1) = (-1)^L h(0)` and fails to approximate `f(x) = x_0` on `[0, 1]` to error
`< 1 / 2`. -/
theorem not_universal_condensed_one :
    ∃ f : Cube 1 → ℂ, Continuous f ∧ (∀ x : Cube 1, ‖f x‖ ^ 2 ≤ 1) ∧
      ∀ (L : ℕ), ∀ h ∈ condensedMultiQubitSet 1 L,
        ∃ x : Cube 1, (1 / 2 : ℝ) ≤ ‖f x - h x‖ := by
  let f : Cube 1 → ℂ := fun x ↦ (x.1 0 : ℂ)
  refine ⟨f, Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val),
    fun x ↦ ?_, ?_⟩
  · have hx := x.2 0
    simp only [f, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    nlinarith [hx.1, hx.2]
  · rintro L h ⟨R, R₀, lam, rfl⟩
    have hV0 : condensedEncodingGate 1 (cubeZero 1).1 = 1 := by
      rw [condensedEncodingGate_eq_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [cubeZero_val]
    have hV1 : condensedEncodingGate 1 (cubeBasis (0 : Fin 1)).1 =
        (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [condensedEncodingGate_eq_diagonal]
      ext i j
      fin_cases i <;> fin_cases j
      · simp only [Matrix.diagonal_apply_eq, Fin.zero_eta, Fin.val_zero, zero_lt_one, ↓reduceDIte,
          cubeBasis_val, ↓reduceIte, Complex.ofReal_one, mul_one, Nat.cast_one, div_one,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
        rw [mul_comm I (Real.pi : ℂ), Complex.exp_pi_mul_I]
      · simp
      · simp
      · simp only [Matrix.diagonal_apply_eq, Fin.mk_one, Fin.val_one, lt_self_iff_false,
          ↓reduceDIte, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
          cubeBasis_val, ↓reduceIte, Complex.ofReal_one, mul_one, Nat.cast_one, div_one,
          Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul]
        rw [mul_comm I (Real.pi : ℂ), Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    let s : ℂ := (-1 : ℂ) ^ L
    have hs_norm : ‖s‖ = 1 := by simp [s]
    have hcirc : multiQubitCircuit (condensedEncodingGate 1) L R R₀ lam (cubeBasis 0).1 =
        s • multiQubitCircuit (condensedEncodingGate 1) L R R₀ lam (cubeZero 1).1 := by
      rw [multiQubitCircuit_eq, multiQubitCircuit_eq, hV0, hV1]
      have hfac : (fun j : Fin L ↦
          (R j : Matrix (Fin 2) (Fin 2) ℂ) * ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
          (fun j : Fin L ↦ (-1 : ℂ) • ((R j : Matrix (Fin 2) (Fin 2) ℂ) * 1)) := by
        funext j; rw [Matrix.mul_smul]
      rw [hfac, matProd_smul, Matrix.smul_mul]
    have hmf : circuitOutput (multiQubitCircuit (condensedEncodingGate 1) L R R₀ lam
          (cubeBasis 0).1) =
        s * circuitOutput (multiQubitCircuit (condensedEncodingGate 1) L R R₀ lam
          (cubeZero 1).1) := by
      simp only [circuitOutput_eq, hcirc, Matrix.smul_apply, smul_eq_mul]
    set u := circuitOutput (multiQubitCircuit (condensedEncodingGate 1) L R R₀ lam (cubeZero 1).1)
    have hf0 : f (cubeZero 1) = 0 := by simp [f, cubeZero_val]
    have hf1 : f (cubeBasis 0) = 1 := by simp [f, cubeBasis_val]
    have htri : (1 : ℝ) ≤ ‖0 - u‖ + ‖1 - s * u‖ := by
      have hsplit : (1 : ℂ) = s * (u - 0) + (1 - s * u) := by ring
      calc (1 : ℝ) = ‖(1 : ℂ)‖ := norm_one.symm
        _ = ‖s * (u - 0) + (1 - s * u)‖ := by rw [← hsplit]
        _ ≤ ‖s * (u - 0)‖ + ‖1 - s * u‖ := norm_add_le _ _
        _ = ‖0 - u‖ + ‖1 - s * u‖ := by rw [norm_mul, hs_norm, one_mul, norm_sub_rev]
    by_cases h0 : (1 / 2 : ℝ) ≤ ‖0 - u‖
    · exact ⟨cubeZero 1, by dsimp only; rw [hf0]; exact h0⟩
    · exact ⟨cubeBasis 0, by dsimp only; rw [hf1, hmf]; linarith⟩

/-! ### Cyclic Cancellation and Monotonicity -/

private lemma condensedEncodingGate_zero (m : ℕ) :
    condensedEncodingGate m 0 = 1 := by
  rw [condensedEncodingGate_eq_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Pi.zero_apply]
    split_ifs <;> simp
  · simp [hij]

private lemma condensedEncodingGate_cancel (m : ℕ) :
    IsMQRealizable (condensedEncodingGate m) (m + 1) (fun _ ↦ 1) := by
  let shift : Fin (m + 1) → Equiv.Perm (Fin (m + 1)) := fun r ↦ Equiv.addRight r
  have hfac : ∀ r : Fin (m + 1),
      IsMQRealizable (condensedEncodingGate m) 1
        (fun x ↦ signedPermSU (shift r) * condensedEncodingGate m x *
          (signedPermSU (shift r))ᴴ) := fun r ↦ by
    have hS := signedPermSU_mem_specialUnitaryGroup (shift r)
    exact isMQRealizable_single (condensedEncodingGate m) hS
      (specialUnitaryGroup_conjTranspose_mem hS)
  have hprod := isMQRealizable_cast (by ring : (m + 1) * 1 = m + 1)
    (isMQRealizable_matProd (m + 1) 1 _ hfac)
  have heq : (fun x : Fin m → ℝ ↦
      matProd (m + 1) (fun r ↦ signedPermSU (shift r) * condensedEncodingGate m x *
        (signedPermSU (shift r))ᴴ)) = fun _ ↦ 1 := by
    funext x
    let d : Fin (m + 1) → ℂ := fun idx ↦
      if h : idx.val < m then
        Complex.exp (I * (Real.pi * x ⟨idx.val, h⟩ / m))
      else
        Complex.exp (-(I * (Real.pi * (∑ k : Fin m, x k) / m)))
    have hV : condensedEncodingGate m x = Matrix.diagonal d := condensedEncodingGate_eq_diagonal m x
    have hdet1 : ∏ j : Fin (m + 1), d j = 1 := by
      have hsu := (Matrix.mem_specialUnitaryGroup_iff.mp
        (condensedEncodingGate_mem_specialUnitaryGroup m x)).2
      rw [hV, Matrix.det_diagonal] at hsu
      exact hsu
    have hrew : (fun r : Fin (m + 1) ↦
        signedPermSU (shift r) * condensedEncodingGate m x * (signedPermSU (shift r))ᴴ) =
        fun r : Fin (m + 1) ↦ Matrix.diagonal (fun i ↦ d ((shift r).symm i)) := by
      funext r
      rw [hV, signedPermSU_conj_diagonal]
    rw [hrew, matProd_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
      let e : Fin (m + 1) ≃ Fin (m + 1) :=
        { toFun := fun r ↦ i - r
          invFun := fun s ↦ i - s
          left_inv := fun r ↦ by simp
          right_inv := fun s ↦ by simp }
      have hshift_inv : ∀ r : Fin (m + 1), (shift r).symm i = e r := fun r ↦ by
        simp [shift, e, sub_eq_add_neg]
      simp_rw [hshift_inv]
      rw [Equiv.prod_comp e d, hdet1]
    · simp [hij]
  rwa [heq] at hprod

/-- Monotonicity of `condensedMultiQubitFamily m`: every depth-`(m + 1) L` circuit embeds into
depth `(m + 1) (L + 1)` by prepending a full `(m + 1)`-cycle of permutations whose diagonal
phases cancel identically (`det V'_m(x) = 1`). -/
theorem condensedMultiQubitFamily_mono (m L : ℕ) :
    condensedMultiQubitFamily m L ⊆ condensedMultiQubitFamily m (L + 1) := by
  rintro h ⟨R, R₀, lam, rfl⟩
  have hreal : IsMQRealizable (condensedEncodingGate m) ((m + 1) * L)
      (fun x ↦ multiQubitCircuit (condensedEncodingGate m) ((m + 1) * L) R R₀ lam x) := by
    rw [isMQRealizable_iff]
    refine ⟨R, R₀ * ⟨condensedEncodingGate m lam,
        condensedEncodingGate_mem_specialUnitaryGroup m lam⟩, fun x ↦ ?_⟩
    rw [multiQubitCircuit_eq]
    rfl
  obtain ⟨R', R₀', hR'⟩ := isMQRealizable_iff.mp
    (isMQRealizable_cast (by ring : (m + 1) * L + (m + 1) = (m + 1) * (L + 1))
      (isMQRealizable_mul (condensedEncodingGate_cancel m) hreal))
  refine ⟨R', R₀', 0, ?_⟩
  funext x
  have hmat : multiQubitCircuit (condensedEncodingGate m) ((m + 1) * (L + 1)) R' R₀' 0 x.1 =
      multiQubitCircuit (condensedEncodingGate m) ((m + 1) * L) R R₀ lam x.1 := by
    rw [multiQubitCircuit_eq, condensedEncodingGate_zero, Matrix.mul_one]
    have hx := hR' x.1
    rw [Matrix.one_mul] at hx
    exact hx.symm
  rw [hmat]

/-! ### Coordinate Isolation and Exact Pair Phase Cancellation (`m ≥ 2`) -/

/-- Explicit inverse of `Fin.succAbove p` on `{i : Fin (m + 1) | i ≠ p}`. -/
private def unSuccAbove {m : ℕ} (p i : Fin (m + 1)) (hi : i ≠ p) : Fin m :=
  if h : i.1 < p.1 then ⟨i.1, by omega⟩
  else ⟨i.1 - 1, by have : i.1 ≠ p.1 := fun heq ↦ hi (Fin.ext heq); omega⟩

private lemma succAbove_unSuccAbove {m : ℕ} (p i : Fin (m + 1)) (hi : i ≠ p) :
    p.succAbove (unSuccAbove p i hi) = i := by
  have hne : i.1 ≠ p.1 := fun heq ↦ hi (Fin.ext heq)
  unfold unSuccAbove Fin.succAbove
  split_ifs with h1 h2 h3
  · ext; rfl
  · exfalso; exact h2 (Fin.lt_def.mpr h1)
  · exfalso; have hlt : i.1 - 1 < p.1 := Fin.lt_def.mp h3; omega
  · ext; simp only [Fin.val_succ]; omega

private lemma unSuccAbove_succAbove {m : ℕ} (p : Fin (m + 1)) (j : Fin m) :
    unSuccAbove p (p.succAbove j) (Fin.succAbove_ne p j) = j := by
  unfold unSuccAbove Fin.succAbove
  split_ifs with h1 h2 h3
  · ext; rfl
  · exfalso; exact h2 (Fin.lt_def.mp h1)
  · exfalso
    simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h3
    omega
  · ext; simp only [Fin.val_succ]; omega

/-- Permutation of `Fin (m + 1)` fixing `p` and shifting `p.succAbove j ↦ p.succAbove (j + r)`. -/
private def fixCycle {m : ℕ} [NeZero m] (p : Fin (m + 1)) (r : Fin m) :
    Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i = p then p else p.succAbove (unSuccAbove p i h + r)
  invFun i := if h : i = p then p else p.succAbove (unSuccAbove p i h - r)
  left_inv i := by
    by_cases h : i = p
    · simp [h]
    · have hne : p.succAbove (unSuccAbove p i h + r) ≠ p := Fin.succAbove_ne p _
      simp only [h, hne, ↓reduceDIte, unSuccAbove_succAbove, add_sub_cancel_right,
        succAbove_unSuccAbove]
  right_inv i := by
    by_cases h : i = p
    · simp [h]
    · have hne : p.succAbove (unSuccAbove p i h - r) ≠ p := Fin.succAbove_ne p _
      simp only [h, hne, ↓reduceDIte, unSuccAbove_succAbove, sub_add_cancel,
        succAbove_unSuccAbove]

/-- Product of `m` cyclic conjugates fixing `p` applied to any determinant-1 diagonal matrix
`diag(f)` equals `diag(i ↦ if i = p then (f p)^m else (f p)⁻¹)`. -/
private lemma fixCycle_diag_prod {m : ℕ} [NeZero m] (p : Fin (m + 1)) (f : Fin (m + 1) → ℂ)
    (hdet : ∏ j : Fin (m + 1), f j = 1) (hfp : f p ≠ 0) :
    matProd m (fun r : Fin m ↦
      signedPermSU (fixCycle p r) * Matrix.diagonal f * (signedPermSU (fixCycle p r))ᴴ) =
      Matrix.diagonal (fun i : Fin (m + 1) ↦ if i = p then f p ^ m else (f p)⁻¹) := by
  have hrew : (fun r : Fin m ↦
      signedPermSU (fixCycle p r) * Matrix.diagonal f * (signedPermSU (fixCycle p r))ᴴ) =
      fun r : Fin m ↦ Matrix.diagonal (fun i ↦ f ((fixCycle p r).symm i)) := by
    funext r
    exact signedPermSU_conj_diagonal (fixCycle p r) f
  rw [hrew, matProd_diagonal]
  congr 1
  funext i
  by_cases hip : i = p
  · subst hip
    simp only [↓reduceIte]
    have hfix : ∀ r : Fin m, (fixCycle i r).symm i = i := fun r ↦ by simp [fixCycle]
    simp_rw [hfix]
    simp
  · simp only [hip, ↓reduceIte]
    let j₀ : Fin m := unSuccAbove p i hip
    have hinv : ∀ r : Fin m, (fixCycle p r).symm i = p.succAbove (j₀ - r) := fun r ↦ by
      simp [fixCycle, hip, j₀]
    simp_rw [hinv]
    let e : Fin m ≃ Fin m :=
      { toFun := fun r ↦ j₀ - r
        invFun := fun s ↦ j₀ - s
        left_inv := fun r ↦ by simp
        right_inv := fun s ↦ by simp }
    have hprod_succ : ∏ r : Fin m, f (p.succAbove (j₀ - r)) =
        ∏ s : Fin m, f (p.succAbove s) := Equiv.prod_comp e (fun s ↦ f (p.succAbove s))
    rw [hprod_succ]
    have hsplit : f p * ∏ s : Fin m, f (p.succAbove s) = ∏ j : Fin (m + 1), f j :=
      (Fin.prod_univ_succAbove f p).symm
    rw [hdet] at hsplit
    exact mul_left_cancel₀ hfp (by rw [hsplit, mul_inv_cancel₀ hfp])

private lemma condensed_isolate_A {m : ℕ} [NeZero m] (k : Fin m) :
    IsMQRealizable (condensedEncodingGate m) m
      (fun x ↦ Matrix.diagonal (fun i : Fin (m + 1) ↦
        if i = 0 then Complex.exp (I * (Real.pi * x k))
        else Complex.exp (-(I * (Real.pi * x k / m))))) := by
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hfac : ∀ r : Fin m,
      IsMQRealizable (condensedEncodingGate m) 1
        (fun x ↦ signedPermSU (fixCycle k.castSucc r) * condensedEncodingGate m x *
          (signedPermSU (fixCycle k.castSucc r))ᴴ) := fun r ↦ by
    have hS := signedPermSU_mem_specialUnitaryGroup (fixCycle k.castSucc r)
    exact isMQRealizable_single (condensedEncodingGate m) hS
      (specialUnitaryGroup_conjTranspose_mem hS)
  have hA' : IsMQRealizable (condensedEncodingGate m) m
      (fun x ↦ matProd m (fun r : Fin m ↦
        signedPermSU (fixCycle k.castSucc r) * condensedEncodingGate m x *
          (signedPermSU (fixCycle k.castSucc r))ᴴ)) :=
    isMQRealizable_cast (Nat.mul_one m) (isMQRealizable_matProd m 1 _ hfac)
  have hswS := signedPermSU_mem_specialUnitaryGroup (Equiv.swap (0 : Fin (m + 1)) k.castSucc)
  have hA := isMQRealizable_mul_right (specialUnitaryGroup_conjTranspose_mem hswS)
    (isMQRealizable_mul_left hswS hA')
  have heq : (fun x : Fin m → ℝ ↦
      signedPermSU (Equiv.swap (0 : Fin (m + 1)) k.castSucc) *
        matProd m (fun r : Fin m ↦
          signedPermSU (fixCycle k.castSucc r) * condensedEncodingGate m x *
            (signedPermSU (fixCycle k.castSucc r))ᴴ) *
        (signedPermSU (Equiv.swap (0 : Fin (m + 1)) k.castSucc))ᴴ) =
      (fun x ↦ Matrix.diagonal (fun i : Fin (m + 1) ↦
        if i = 0 then Complex.exp (I * (Real.pi * x k))
        else Complex.exp (-(I * (Real.pi * x k / m))))) := by
    funext x
    let d : Fin (m + 1) → ℂ := fun idx ↦
      if h : idx.val < m then
        Complex.exp (I * (Real.pi * x ⟨idx.val, h⟩ / m))
      else
        Complex.exp (-(I * (Real.pi * (∑ j : Fin m, x j) / m)))
    have hV : condensedEncodingGate m x = Matrix.diagonal d := condensedEncodingGate_eq_diagonal m x
    have hdet1 : ∏ j : Fin (m + 1), d j = 1 := by
      have hsu := (Matrix.mem_specialUnitaryGroup_iff.mp
        (condensedEncodingGate_mem_specialUnitaryGroup m x)).2
      rw [hV, Matrix.det_diagonal] at hsu
      exact hsu
    have hdk : d k.castSucc = Complex.exp (I * (Real.pi * x k / m)) := by
      simp only [d, Fin.val_castSucc, k.isLt, ↓reduceDIte, Fin.eta]
    simp_rw [hV]
    rw [fixCycle_diag_prod k.castSucc d hdet1 (by rw [hdk]; exact Complex.exp_ne_zero _),
      signedPermSU_conj_diagonal]
    congr 1
    funext i
    rw [hdk]
    by_cases hi0 : i = 0
    · subst hi0
      simp only [Equiv.symm_swap, Equiv.swap_apply_left, ↓reduceIte, ← Complex.exp_nat_mul]
      congr 1
      field_simp [hm0]
    · have hne : (Equiv.swap (0 : Fin (m + 1)) k.castSucc).symm i ≠ k.castSucc := by
        rw [Equiv.symm_swap]
        intro h
        have h' := congr_arg (Equiv.swap (0 : Fin (m + 1)) k.castSucc) h
        simp only [Equiv.swap_apply_self, Equiv.swap_apply_right] at h'
        exact hi0 h'
      simp only [hi0, hne, ↓reduceIte, Complex.exp_neg]
  rwa [heq] at hA

private lemma condensed_isolate_B {m : ℕ} (hm : 2 ≤ m) (k : Fin m) :
    IsMQRealizable (condensedEncodingGate m) (m * m)
      (fun x ↦ Matrix.diagonal (fun i : Fin (m + 1) ↦
        if i = ⟨1, by omega⟩ then Complex.exp (-(I * (Real.pi * x k)))
        else Complex.exp (I * (Real.pi * x k / m)))) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let p1 : Fin (m + 1) := ⟨1, by omega⟩
  let Ak : (Fin m → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun x ↦
    Matrix.diagonal (fun i : Fin (m + 1) ↦
      if i = 0 then Complex.exp (I * (Real.pi * x k))
      else Complex.exp (-(I * (Real.pi * x k / m))))
  have hAk_real : IsMQRealizable (condensedEncodingGate m) m Ak := condensed_isolate_A k
  have hfac : ∀ r : Fin m,
      IsMQRealizable (condensedEncodingGate m) m
        (fun x ↦ signedPermSU (fixCycle p1 r) * Ak x * (signedPermSU (fixCycle p1 r))ᴴ) := by
    intro r
    have hS := signedPermSU_mem_specialUnitaryGroup (fixCycle p1 r)
    exact isMQRealizable_mul_right (specialUnitaryGroup_conjTranspose_mem hS)
      (isMQRealizable_mul_left hS hAk_real)
  have hB := isMQRealizable_matProd m m _ hfac
  have heq : (fun x : Fin m → ℝ ↦
      matProd m (fun r : Fin m ↦
        signedPermSU (fixCycle p1 r) * Ak x * (signedPermSU (fixCycle p1 r))ᴴ)) =
      (fun x ↦ Matrix.diagonal (fun i : Fin (m + 1) ↦
        if i = p1 then Complex.exp (-(I * (Real.pi * x k)))
        else Complex.exp (I * (Real.pi * x k / m)))) := by
    funext x
    let g : Fin (m + 1) → ℂ := fun i ↦
      if i = 0 then Complex.exp (I * (Real.pi * x k))
      else Complex.exp (-(I * (Real.pi * x k / m)))
    have hdet1 : ∏ j : Fin (m + 1), g j = 1 := by
      rw [Fin.prod_univ_succ]
      simp only [g, ↓reduceIte, Fin.succ_ne_zero, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Complex.exp_nat_mul, ← Complex.exp_add]
      have harg : I * (↑Real.pi * ↑(x k)) + ↑m * -(I * (↑Real.pi * ↑(x k) / ↑m)) = 0 := by
        field_simp [hm0]; ring
      rw [harg, Complex.exp_zero]
    have hgp1 : g p1 = Complex.exp (-(I * (Real.pi * x k / m))) := by
      have hp10 : p1 ≠ 0 := by intro h; have := congr_arg Fin.val h; simp [p1] at this
      simp [g, hp10]
    rw [fixCycle_diag_prod p1 g hdet1 (by rw [hgp1]; exact Complex.exp_ne_zero _)]
    congr 1
    funext i
    rw [hgp1]
    by_cases hi : i = p1
    · subst hi
      simp only [↓reduceIte, ← Complex.exp_nat_mul]
      congr 1
      field_simp [hm0]
    · simp only [hi, ↓reduceIte, ← Complex.exp_neg, neg_neg]
  rwa [heq] at hB

/-- Exact pair-cancellation identity for `condensedEncodingGate m` (`m ≥ 2`): for any `U₁, U₂ ∈
SU(2)` and coordinate `k : Fin m`, the `m(m + 1)`-query product `(pad U₂ * B_k(x)) *
(pad U₁ * A_k(x))` equals `pad ((U₂ * rotZ (α_m x_k)) * (U₁ * rotZ (α_m x_k)))` with effective
frequency `α_m = π (m + 1) / (2 m) ∈ (0, π)`. -/
private lemma condensed_pair_embed {m : ℕ} (hm : 2 ≤ m) (k : Fin m)
    {U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (hU₁ : U₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (hU₂ : U₂ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    let α : ℝ := Real.pi * ((m : ℝ) + 1) / (2 * (m : ℝ))
    IsMQRealizable (condensedEncodingGate m) (m * (m + 1))
      (fun x ↦ padWithIdentity (D := m + 1)
        ((U₂ * rotZ (α * x k)) * (U₁ * rotZ (α * x k)))) := by
  have : NeZero m := ⟨by omega⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2le : 2 ≤ m + 1 := by omega
  intro α
  let β : ℝ := Real.pi * ((m : ℝ) - 1) / (2 * (m : ℝ))
  let Ak : (Fin m → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun x ↦
    Matrix.diagonal (fun i : Fin (m + 1) ↦
      if i = 0 then Complex.exp (I * (Real.pi * x k))
      else Complex.exp (-(I * (Real.pi * x k / m))))
  let Bk : (Fin m → ℝ) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun x ↦
    Matrix.diagonal (fun i : Fin (m + 1) ↦
      if i = ⟨1, by omega⟩ then Complex.exp (-(I * (Real.pi * x k)))
      else Complex.exp (I * (Real.pi * x k / m)))
  have h1 := isMQRealizable_mul_left (padWithIdentity_mem_specialUnitaryGroup h2le hU₁)
    (condensed_isolate_A k)
  have h2 := isMQRealizable_mul_left (padWithIdentity_mem_specialUnitaryGroup h2le hU₂)
    (condensed_isolate_B hm k)
  have hmul := isMQRealizable_cast (by ring : m + m * m = m * (m + 1))
    (isMQRealizable_mul h2 h1)
  have hrot_diag : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) (r c : Fin 2),
      (U * rotZ t) r c = U r c * rotZ t c c := fun U t r c ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases c <;> simp
  have heq : (fun x : Fin m → ℝ ↦
      (padWithIdentity (D := m + 1) U₂ * Bk x) * (padWithIdentity (D := m + 1) U₁ * Ak x)) =
      fun x ↦ padWithIdentity (D := m + 1) ((U₂ * rotZ (α * x k)) * (U₁ * rotZ (α * x k))) := by
    funext x
    ext i j
    have hmulA : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin (m + 1)),
        (padWithIdentity (D := m + 1) U * Ak x) r c =
          if hr : r.1 < 2 then
            if hc : c.1 < 2 then
              Complex.exp (I * (β * x k)) * (U * rotZ (α * x k)) ⟨r.1, hr⟩ ⟨c.1, hc⟩
            else 0
          else
            if r = c then Complex.exp (-(I * (Real.pi * x k / m))) else 0 := by
      intro U r c
      rw [Matrix.mul_diagonal, padWithIdentity_apply]
      by_cases hr : r.1 < 2
      · by_cases hc : c.1 < 2
        · simp only [hr, hc, ↓reduceDIte, hrot_diag]
          by_cases hc0 : c.1 = 0
          · have hce : c = 0 := Fin.ext hc0
            have hc2 : (⟨c.1, hc⟩ : Fin 2) = 0 := by ext; simp [hc0]
            rw [hc2, rotZ_apply_00]
            simp only [hce, ↓reduceIte]
            calc U ⟨r.1, hr⟩ 0 * Complex.exp (I * (↑Real.pi * ↑(x k)))
                = U ⟨r.1, hr⟩ 0 * (Complex.exp (I * (↑β * ↑(x k))) *
                    Complex.exp (I * ↑(α * x k))) := by
                  congr 1; rw [← Complex.exp_add]; congr 1
                  dsimp [α, β]; push_cast; field_simp [hm0]; ring
              _ = Complex.exp (I * (↑β * ↑(x k))) *
                    (U ⟨r.1, hr⟩ 0 * Complex.exp (I * ↑(α * x k))) := by ring
          · have hce : c ≠ 0 := fun h ↦ hc0 (congr_arg Fin.val h)
            have hc2 : (⟨c.1, hc⟩ : Fin 2) = 1 := by ext; simp; omega
            rw [hc2, rotZ_apply_11]
            simp only [hce, ↓reduceIte]
            calc U ⟨r.1, hr⟩ 1 * Complex.exp (-(I * (↑Real.pi * ↑(x k) / ↑m)))
                = U ⟨r.1, hr⟩ 1 * (Complex.exp (I * (↑β * ↑(x k))) *
                    Complex.exp (-(I * ↑(α * x k)))) := by
                  congr 1; rw [← Complex.exp_add]; congr 1
                  dsimp [α, β]; push_cast; field_simp [hm0]; ring
              _ = Complex.exp (I * (↑β * ↑(x k))) *
                    (U ⟨r.1, hr⟩ 1 * Complex.exp (-(I * ↑(α * x k)))) := by ring
        · simp [hr, hc]
      · simp only [hr, ↓reduceDIte]
        by_cases hrc : r = c
        · subst hrc
          have hr0 : r ≠ 0 := fun h ↦ hr (by simp [h])
          simp [hr0]
        · simp [hrc]
    have hmulB : ∀ (U : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin (m + 1)),
        (padWithIdentity (D := m + 1) U * Bk x) r c =
          if hr : r.1 < 2 then
            if hc : c.1 < 2 then
              Complex.exp (-(I * (β * x k))) * (U * rotZ (α * x k)) ⟨r.1, hr⟩ ⟨c.1, hc⟩
            else 0
          else
            if r = c then Complex.exp (I * (Real.pi * x k / m)) else 0 := by
      intro U r c
      rw [Matrix.mul_diagonal, padWithIdentity_apply]
      by_cases hr : r.1 < 2
      · by_cases hc : c.1 < 2
        · simp only [hr, hc, ↓reduceDIte, hrot_diag]
          by_cases hc1 : c.1 = 1
          · have hce : c = ⟨1, by omega⟩ := Fin.ext hc1
            have hc2 : (⟨c.1, hc⟩ : Fin 2) = 1 := by ext; simp [hc1]
            rw [hc2, rotZ_apply_11]
            simp only [hce, ↓reduceIte]
            calc U ⟨r.1, hr⟩ 1 * Complex.exp (-(I * (↑Real.pi * ↑(x k))))
                = U ⟨r.1, hr⟩ 1 * (Complex.exp (-(I * (↑β * ↑(x k)))) *
                    Complex.exp (-(I * ↑(α * x k)))) := by
                  congr 1; rw [← Complex.exp_add]; congr 1
                  dsimp [α, β]; push_cast; field_simp [hm0]; ring
              _ = Complex.exp (-(I * (↑β * ↑(x k)))) *
                    (U ⟨r.1, hr⟩ 1 * Complex.exp (-(I * ↑(α * x k)))) := by ring
          · have hce : c ≠ ⟨1, by omega⟩ := fun h ↦ hc1 (congr_arg Fin.val h)
            have hc2 : (⟨c.1, hc⟩ : Fin 2) = 0 := by apply Fin.ext; change c.1 = 0; omega
            rw [hc2, rotZ_apply_00]
            simp only [hce, ↓reduceIte]
            calc U ⟨r.1, hr⟩ 0 * Complex.exp (I * (↑Real.pi * ↑(x k) / ↑m))
                = U ⟨r.1, hr⟩ 0 * (Complex.exp (-(I * (↑β * ↑(x k)))) *
                    Complex.exp (I * ↑(α * x k))) := by
                  congr 1; rw [← Complex.exp_add]; congr 1
                  dsimp [α, β]; push_cast; field_simp [hm0]; ring
              _ = Complex.exp (-(I * (↑β * ↑(x k)))) *
                    (U ⟨r.1, hr⟩ 0 * Complex.exp (I * ↑(α * x k))) := by ring
        · simp [hr, hc]
      · simp only [hr, ↓reduceDIte]
        by_cases hrc : r = c
        · subst hrc
          have hr1 : r ≠ ⟨1, by omega⟩ := fun h ↦ hr (by simp [h])
          simp [hr1]
        · simp [hrc]
    rw [Matrix.mul_apply, padWithIdentity_apply]
    simp_rw [hmulB U₂, hmulA U₁]
    by_cases hi : i.1 < 2
    · by_cases hj : j.1 < 2
      · simp only [hi, hj, ↓reduceDIte]
        have hsub : Finset.univ.filter (fun l : Fin (m + 1) ↦ l.1 < 2) ⊆ Finset.univ :=
          Finset.filter_subset _ _
        rw [← Finset.sum_subset hsub]
        · rw [Matrix.mul_apply]
          refine Finset.sum_bij (fun l hl ↦ ⟨l.1, (Finset.mem_filter.mp hl).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro a _ b _ hab; exact Fin.ext (Fin.mk.inj hab)
          · intro b _
            exact ⟨⟨b.1, lt_of_lt_of_le b.isLt h2le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩
          · intro l hl
            have hl2 : l.1 < 2 := (Finset.mem_filter.mp hl).2
            simp only [hl2, ↓reduceDIte]
            calc Complex.exp (-(I * (↑β * ↑(x k)))) *
                  (U₂ * rotZ (α * x k)) ⟨i.1, hi⟩ ⟨l.1, hl2⟩ *
                  (Complex.exp (I * (↑β * ↑(x k))) *
                    (U₁ * rotZ (α * x k)) ⟨l.1, hl2⟩ ⟨j.1, hj⟩)
                = (Complex.exp (-(I * (↑β * ↑(x k)))) * Complex.exp (I * (↑β * ↑(x k)))) *
                  ((U₂ * rotZ (α * x k)) ⟨i.1, hi⟩ ⟨l.1, hl2⟩ *
                    (U₁ * rotZ (α * x k)) ⟨l.1, hl2⟩ ⟨j.1, hj⟩) := by ring
              _ = (U₂ * rotZ (α * x k)) ⟨i.1, hi⟩ ⟨l.1, hl2⟩ *
                    (U₁ * rotZ (α * x k)) ⟨l.1, hl2⟩ ⟨j.1, hj⟩ := by
                  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        · intro l _ hl
          have hl2 : ¬ l.1 < 2 := by simpa using hl
          simp [hl2]
      · simp only [hi, hj, ↓reduceDIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        by_cases hl : l.1 < 2 <;> simp [hl]
    · simp only [hi, ↓reduceDIte]
      rw [Finset.sum_eq_single i]
      · simp only [hi, ↓reduceDIte, ↓reduceIte]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        · simp [hij]
      · intro l _ hli
        simp [Ne.symm hli]
      · intro hm'; exact absurd (Finset.mem_univ i) hm'
  rwa [heq] at hmul

/-- Exact `O(m²)`-overhead embedding of any single-qubit
`multiFixedCircuit (π (m + 1) / (2 m)) L (2 * K)` into `condensedMultiQubitSet m
((m + 1) * (L * m * K * m))` for `m ≥ 2`. The depth ratio relative to the single-qubit query
count `L * m * (2 * K)` is `m (m + 1) / 2 = O(m²)`. -/
theorem condensedMultiQubit_embeds_multiFixed {m : ℕ} (hm : 2 ≤ m) (L K : ℕ)
    (θ φ : Fin L → Fin m → Fin (2 * K) → ℝ) (θ₀ φ₀ lam : ℝ) :
    ∃ (R : Fin ((m + 1) * (L * m * K * m)) → Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ)
      (R₀ : Matrix.specialUnitaryGroup (Fin (m + 1)) ℂ),
      ∀ x : Fin m → ℝ,
        circuitOutput (multiQubitCircuit (condensedEncodingGate m)
            ((m + 1) * (L * m * K * m)) R R₀ 0 x) =
          circuitOutput (multiFixedCircuit (Real.pi * ((m : ℝ) + 1) / (2 * (m : ℝ)))
            L (2 * K) θ φ θ₀ φ₀ lam x) := by
  have h2le : 2 ≤ m + 1 := by omega
  let α : ℝ := Real.pi * ((m : ℝ) + 1) / (2 * (m : ℝ))
  have hblk_real : ∀ (K' : ℕ) (k : Fin m) (θb φb : Fin (2 * K') → ℝ),
      IsMQRealizable (condensedEncodingGate m) (K' * (m * (m + 1)))
        (fun x ↦ padWithIdentity (D := m + 1) (oneGateBlock α (2 * K') θb φb (x k))) := by
    intro K'
    induction K' with
    | zero =>
      intro k θb φb
      have h1 : (fun x : Fin m → ℝ ↦
          padWithIdentity (D := m + 1) (oneGateBlock α 0 θb φb (x k))) = fun _ ↦ 1 :=
        funext fun x ↦ by rw [oneGateBlock_eq_matProd, matProd_zero, padWithIdentity_one]
      rw [Nat.zero_mul, h1]
      exact isMQRealizable_const (condensedEncodingGate m) (one_mem _)
    | succ K' ih =>
      intro k θb φb
      let θtail : Fin (2 * K') → ℝ := fun n ↦ θb ⟨n.1, by omega⟩
      let φtail : Fin (2 * K') → ℝ := fun n ↦ φb ⟨n.1, by omega⟩
      have htail := ih k θtail φtail
      let idx1 : Fin (2 * (K' + 1)) := ⟨2 * K', by omega⟩
      let idx2 : Fin (2 * (K' + 1)) := ⟨2 * K' + 1, by omega⟩
      have hpair := condensed_pair_embed hm k
        (mul_mem (rotZ_mem_specialUnitaryGroup (θb idx1))
          (rotY_mem_specialUnitaryGroup (φb idx1)))
        (mul_mem (rotZ_mem_specialUnitaryGroup (θb idx2))
          (rotY_mem_specialUnitaryGroup (φb idx2)))
      have hmul := isMQRealizable_cast
        (by ring : K' * (m * (m + 1)) + m * (m + 1) = (K' + 1) * (m * (m + 1)))
        (isMQRealizable_mul hpair htail)
      have heq : (fun x : Fin m → ℝ ↦
          padWithIdentity (D := m + 1)
            (((rotZ (θb idx2) * rotY (φb idx2)) * rotZ (α * x k)) *
              ((rotZ (θb idx1) * rotY (φb idx1)) * rotZ (α * x k))) *
            padWithIdentity (D := m + 1) (oneGateBlock α (2 * K') θtail φtail (x k))) =
          fun x ↦ padWithIdentity (D := m + 1) (oneGateBlock α (2 * (K' + 1)) θb φb (x k)) := by
        funext x
        rw [← padWithIdentity_mul h2le]
        congr 1
        rw [oneGateBlock_eq_matProd, oneGateBlock_eq_matProd]
        have hstep : matProd (2 * K' + 2)
            (fun n : Fin (2 * K' + 2) ↦ rotZ (θb n) * rotY (φb n) * rotZ (α * x k)) =
            (rotZ (θb idx2) * rotY (φb idx2) * rotZ (α * x k)) *
            ((rotZ (θb idx1) * rotY (φb idx1) * rotZ (α * x k)) *
              matProd (2 * K') (fun n ↦ rotZ (θtail n) * rotY (φtail n) * rotZ (α * x k))) := by
          rw [matProd_succ, matProd_succ]
          rfl
        rw [Matrix.mul_assoc]
        exact hstep.symm
      rwa [heq] at hmul
  have hgen : ∀ n (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
      matProd n (fun i ↦ padWithIdentity (D := m + 1) (M i)) =
        padWithIdentity (D := m + 1) (matProd n M) := by
    intro n M
    induction n with
    | zero => rw [matProd_zero, matProd_zero, padWithIdentity_one]
    | succ n ih => simp only [matProd_succ, ih, ← padWithIdentity_mul h2le]
  have hlayer_real : ∀ j : Fin L,
      IsMQRealizable (condensedEncodingGate m) (m * (K * (m * (m + 1))))
        (fun x ↦ padWithIdentity (D := m + 1)
          (matProd m (fun k ↦ oneGateBlock α (2 * K) (θ j k) (φ j k) (x k)))) := by
    intro j
    have h1 := isMQRealizable_matProd m (K * (m * (m + 1)))
      (fun k x ↦ padWithIdentity (D := m + 1) (oneGateBlock α (2 * K) (θ j k) (φ j k) (x k)))
      (fun k ↦ hblk_real K k (θ j k) (φ j k))
    have hprod_pad : (fun x : Fin m → ℝ ↦
        matProd m (fun k ↦ padWithIdentity (D := m + 1)
          (oneGateBlock α (2 * K) (θ j k) (φ j k) (x k)))) =
        fun x ↦ padWithIdentity (D := m + 1)
          (matProd m (fun k ↦ oneGateBlock α (2 * K) (θ j k) (φ j k) (x k))) :=
      funext fun x ↦ hgen m _
    rwa [hprod_pad] at h1
  let U₀ : Matrix (Fin 2) (Fin 2) ℂ := rotZ θ₀ * rotY φ₀ * rotZ lam
  have hU₀ : U₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    mul_mem (mul_mem (rotZ_mem_specialUnitaryGroup θ₀) (rotY_mem_specialUnitaryGroup φ₀))
      (rotZ_mem_specialUnitaryGroup lam)
  have hall_raw := isMQRealizable_mul_right (padWithIdentity_mem_specialUnitaryGroup h2le hU₀)
    (isMQRealizable_matProd L (m * (K * (m * (m + 1)))) _ hlayer_real)
  have hall : IsMQRealizable (condensedEncodingGate m) ((m + 1) * (L * m * K * m))
      (fun x ↦ padWithIdentity (D := m + 1)
        (multiFixedCircuit α L (2 * K) θ φ θ₀ φ₀ lam x)) := by
    have heq : (fun x : Fin m → ℝ ↦
        matProd L (fun j ↦ padWithIdentity (D := m + 1)
          (matProd m (fun k ↦ oneGateBlock α (2 * K) (θ j k) (φ j k) (x k)))) *
          padWithIdentity (D := m + 1) U₀) =
        fun x ↦ padWithIdentity (D := m + 1) (multiFixedCircuit α L (2 * K) θ φ θ₀ φ₀ lam x) :=
      funext fun x ↦ by rw [hgen L, ← padWithIdentity_mul h2le, multiFixedCircuit_eq]
    rw [heq] at hall_raw
    exact isMQRealizable_cast (by ring) hall_raw
  obtain ⟨R, R₀, hR⟩ := isMQRealizable_iff.mp hall
  refine ⟨R, R₀, fun x ↦ ?_⟩
  have hmat : multiQubitCircuit (condensedEncodingGate m) ((m + 1) * (L * m * K * m)) R R₀ 0 x =
      padWithIdentity (D := m + 1) (multiFixedCircuit α L (2 * K) θ φ θ₀ φ₀ lam x) := by
    rw [multiQubitCircuit_eq, condensedEncodingGate_zero, Matrix.mul_one]
    exact (hR x).symm
  rw [hmat, circuitOutput_eq, circuitOutput_eq, padWithIdentity_apply_00]

/-- **Theorem A9** (`th.multidimension2`, `main.tex:1017-1023`): for every dimension `m ≥ 2`, the
monotone family `condensedMultiQubitFamily m` of multi-qubit fixed-encoding circuits built from
`condensedEncodingGate m` in `SU(m + 1)` is uniformly universal on `[0, 1]^m` for all continuous
complex functions `f : [0, 1]^m → ℂ` with `|f(x)|² ≤ 1` (with `O(m²)` depth overhead). -/
theorem universal_multidimension2 {m : ℕ} (hm : 2 ≤ m) :
    IsUniversalUniform (condensedMultiQubitFamily m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  rw [isUniversalUniform_iff]
  refine ⟨condensedMultiQubitFamily_mono m, fun f hf ε hε ↦ ?_⟩
  let α : ℝ := Real.pi * ((m : ℝ) + 1) / (2 * (m : ℝ))
  have hα0 : 0 < α := by positivity
  have hαpi : α < Real.pi := by
    dsimp [α]
    have hm_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hlt : ((m : ℝ) + 1) / (2 * (m : ℝ)) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    calc Real.pi * ((m : ℝ) + 1) / (2 * (m : ℝ))
        = Real.pi * (((m : ℝ) + 1) / (2 * (m : ℝ))) := by ring
      _ < Real.pi * 1 := mul_lt_mul_of_pos_left hlt Real.pi_pos
      _ = Real.pi := mul_one _
  have ht := isUniversalUniform_iff.mp (universal_tunable_reuploading m)
  obtain ⟨L, ht_fn, ht_mem, hft⟩ := ht.2 f hf (ε / 2) (half_pos hε)
  obtain ⟨θ, φ, w, θ₀, φ₀, lam, rfl⟩ := mem_tunableFamily_iff.mp ht_mem
  obtain ⟨K, θ', φ', θ₀', φ₀', lam', happrox⟩ :=
    approx_tunable_by_multiFixed_general hα0 hαpi L θ φ w θ₀ φ₀ lam (half_pos hε)
  obtain ⟨R, R₀, hR⟩ := condensedMultiQubit_embeds_multiFixed hm L K θ' φ' θ₀' φ₀' lam'
  refine ⟨L * m * K * m,
    fun x : Cube m ↦
      circuitOutput (multiQubitCircuit (condensedEncodingGate m)
        ((m + 1) * (L * m * K * m)) R R₀ 0 x.1),
    ⟨R, R₀, 0, rfl⟩, fun x ↦ ?_⟩
  dsimp only
  rw [hR x.1]
  have h1 := hft x
  have h2 := (happrox x).2
  calc ‖f x - circuitOutput (multiFixedCircuit α L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖
      = ‖(f x - circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1)) +
          (circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
            circuitOutput (multiFixedCircuit α L (2 * K) θ' φ' θ₀' φ₀' lam' x.1))‖ := by
        ring_nf
    _ ≤ ‖f x - circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1)‖ +
          ‖circuitOutput (tunableCircuit L θ φ w θ₀ φ₀ lam x.1) -
            circuitOutput (multiFixedCircuit α L (2 * K) θ' φ' θ₀' φ₀' lam' x.1)‖ :=
        norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Set of output functions of depth-`L` multi-qubit circuits on `qubitCount (m + 1)` qubits
using padded `condensedEncodingGate m`. -/
def condensedMultiQubitQubitSet (m L : ℕ) : Set (Cube m → ℂ) :=
  {h | ∃ (R : Fin L → Matrix.specialUnitaryGroup (Fin (2 ^ qubitCount (m + 1))) ℂ)
    (R₀ : Matrix.specialUnitaryGroup (Fin (2 ^ qubitCount (m + 1))) ℂ) (lam : Fin m → ℝ),
    h = fun x : Cube m ↦
      circuitOutput (multiQubitCircuit
        (fun y ↦ padWithIdentity (D := 2 ^ qubitCount (m + 1)) (condensedEncodingGate m y))
        L R R₀ lam x.1)}

/-- Monotone sequence of multi-qubit condensed-encoding circuits on `qubitCount (m + 1)` qubits
(`th.multidimension2`, `main.tex:1017-1025`). -/
def condensedMultiQubitQubitFamily (m L : ℕ) : Set (Cube m → ℂ) :=
  condensedMultiQubitQubitSet m ((m + 1) * L)

/-- **Theorem A9 (explicit qubit Hilbert-space version)**: for every `m ≥ 2`, the monotone family
`condensedMultiQubitQubitFamily m` on `qubitCount (m + 1)` qubits is uniformly universal on
`[0, 1]^m` for all continuous `f : [0, 1]^m → ℂ` with `|f(x)|² ≤ 1`. -/
theorem universal_multidimension2_qubits {m : ℕ} (hm : 2 ≤ m) :
    IsUniversalUniform (condensedMultiQubitQubitFamily m)
      {f : Cube m → ℂ | Continuous f ∧ ∀ x : Cube m, ‖f x‖ ^ 2 ≤ 1} := by
  have hle : m + 1 ≤ 2 ^ qubitCount (m + 1) := le_two_pow_qubitCount (m + 1)
  rw [isUniversalUniform_iff]
  refine ⟨fun L ↦ ?_, fun f hf ε hε ↦ ?_⟩
  · rintro h ⟨R, R₀, lam, rfl⟩
    let Vq : (Fin m → ℝ) → Matrix (Fin (2 ^ qubitCount (m + 1)))
        (Fin (2 ^ qubitCount (m + 1))) ℂ :=
      fun y ↦ padWithIdentity (D := 2 ^ qubitCount (m + 1)) (condensedEncodingGate m y)
    have hVq_su : ∀ y, Vq y ∈ Matrix.specialUnitaryGroup (Fin (2 ^ qubitCount (m + 1))) ℂ :=
      fun y ↦ padWithIdentity_mem_specialUnitaryGroup hle
        (condensedEncodingGate_mem_specialUnitaryGroup m y)
    have hVq_zero : Vq 0 = 1 := by
      dsimp only [Vq]; rw [condensedEncodingGate_zero, padWithIdentity_one]
    have hcancel_q : IsMQRealizable Vq (m + 1) (fun _ ↦ 1) := by
      rw [isMQRealizable_iff]
      obtain ⟨Rc, R₀c, hRc⟩ := isMQRealizable_iff.mp (condensedEncodingGate_cancel m)
      refine ⟨fun j ↦ ⟨padWithIdentity (D := 2 ^ qubitCount (m + 1)) (Rc j : Matrix _ _ ℂ),
          padWithIdentity_mem_specialUnitaryGroup hle (Rc j).2⟩,
        ⟨padWithIdentity (D := 2 ^ qubitCount (m + 1)) (R₀c : Matrix _ _ ℂ),
          padWithIdentity_mem_specialUnitaryGroup hle R₀c.2⟩,
        fun x ↦ ?_⟩
      have hpad := padWithIdentity_multiQubitCircuit hle (condensedEncodingGate m) Rc R₀c 0 x
      rw [multiQubitCircuit_eq, condensedEncodingGate_zero, Matrix.mul_one, ← hRc x,
        padWithIdentity_one] at hpad
      rw [multiQubitCircuit_eq] at hpad
      have h0 : padWithIdentity (D := 2 ^ qubitCount (m + 1)) (condensedEncodingGate m 0) = 1 :=
        hVq_zero
      simpa [Vq, h0, Matrix.mul_one] using hpad
    have hreal : IsMQRealizable Vq ((m + 1) * L)
        (fun x ↦ multiQubitCircuit Vq ((m + 1) * L) R R₀ lam x) := by
      rw [isMQRealizable_iff]
      refine ⟨R, R₀ * ⟨Vq lam, hVq_su lam⟩, fun x ↦ ?_⟩
      rw [multiQubitCircuit_eq]; rfl
    obtain ⟨R', R₀', hR'⟩ := isMQRealizable_iff.mp
      (isMQRealizable_cast
        (by ring : (m + 1) * L + (m + 1) = (m + 1) * (L + 1))
        (isMQRealizable_mul hcancel_q hreal))
    refine ⟨R', R₀', 0, ?_⟩
    funext x
    have hmat : multiQubitCircuit Vq ((m + 1) * (L + 1)) R' R₀' 0 x.1 =
        multiQubitCircuit Vq ((m + 1) * L) R R₀ lam x.1 := by
      rw [multiQubitCircuit_eq, hVq_zero, Matrix.mul_one]
      have hx := hR' x.1
      rw [Matrix.one_mul] at hx
      exact hx.symm
    exact congr_arg circuitOutput hmat.symm
  · have hu := isUniversalUniform_iff.mp (universal_multidimension2 hm)
    obtain ⟨L, g, hg_mem, hfg⟩ := hu.2 f hf ε hε
    obtain ⟨R, R₀, lam, rfl⟩ := mem_condensedMultiQubitFamily_iff.mp hg_mem
    refine ⟨L,
      fun x : Cube m ↦
        circuitOutput (multiQubitCircuit
          (fun y ↦ padWithIdentity (D := 2 ^ qubitCount (m + 1)) (condensedEncodingGate m y))
          ((m + 1) * L)
          (fun j ↦ ⟨padWithIdentity (D := 2 ^ qubitCount (m + 1)) (R j : Matrix _ _ ℂ),
            padWithIdentity_mem_specialUnitaryGroup hle (R j).2⟩)
          ⟨padWithIdentity (D := 2 ^ qubitCount (m + 1)) (R₀ : Matrix _ _ ℂ),
            padWithIdentity_mem_specialUnitaryGroup hle R₀.2⟩
          lam x.1),
      ⟨_, _, lam, rfl⟩, fun x ↦ ?_⟩
    dsimp only
    have hmat := padWithIdentity_multiQubitCircuit hle (condensedEncodingGate m) R R₀ lam x.1
    rw [circuitOutput_eq, ← hmat, padWithIdentity_apply_00]
    have h1 := hfg x
    dsimp only at h1
    rwa [circuitOutput_eq] at h1

/-! ### Joint Non-Vacuity Witnesses on Non-Degenerate Intended-Domain Objects -/

/-- Non-degenerate 2D continuous complex test function `f(x₀, x₁) = (x₀ + i x₁) / 2` on `[0, 1]²`:
non-constant, non-real, continuous, and bounded by `|f(x)|² ≤ 1 / 2 ≤ 1`. -/
private noncomputable def testTarget2D (x : Cube 2) : ℂ :=
  ((x.1 0 : ℂ) + I * (x.1 1 : ℂ)) / 2

private lemma testTarget2D_mem :
    testTarget2D ∈ {f : Cube 2 → ℂ | Continuous f ∧ ∀ x : Cube 2, ‖f x‖ ^ 2 ≤ 1} := by
  refine ⟨?_, fun x ↦ ?_⟩
  · have h0 : Continuous (fun x : Cube 2 ↦ (x.1 0 : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply 0).comp continuous_subtype_val)
    have h1 : Continuous (fun x : Cube 2 ↦ (x.1 1 : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply 1).comp continuous_subtype_val)
    exact (h0.add (continuous_const.mul h1)).div_const 2
  · have hx0 := x.2 0
    have hx1 := x.2 1
    have hnorm : ‖testTarget2D x‖ ^ 2 = (x.1 0 ^ 2 + x.1 1 ^ 2) / 4 := by
      dsimp only [testTarget2D]
      rw [norm_div, div_pow, Complex.norm_ofNat, Complex.sq_norm]
      simp [Complex.normSq_apply]
      ring
    rw [hnorm]
    nlinarith [hx0.1, hx0.2, hx1.1, hx1.2]

/-- Joint non-vacuity witness on the non-degenerate 2D complex target `f(x₀, x₁) = (x₀ + i x₁)/2`
at precision `ε = 1 / 10`: simultaneously produces explicit approximants from all five
multivariate quantum circuit families (`tunableFamily`, `multiFixedFamily (π / 2)`,
`bernsteinFamily`, `denseMultiQubitFamily`, `condensedMultiQubitFamily`), the nested-Fourier
analytic family (`corAnalysisSet`), and Cybenko UAT (`uatFamilyComplex`). -/
theorem nonvacuity_multivariate_universality :
    ∃ (f : Cube 2 → ℂ), Continuous f ∧ (∀ x : Cube 2, ‖f x‖ ^ 2 ≤ 1) ∧
      f (cubeZero 2) ≠ f (cubeBasis 0) ∧ (f (cubeBasis 1)).im ≠ 0 ∧
      (∃ L, ∃ g ∈ tunableFamily 2 L, ∀ x, ‖f x - g x‖ ≤ 1 / 10) ∧
      (∃ L, ∃ g ∈ multiFixedFamily (Real.pi / 2) 2 L, ∀ x, ‖f x - g x‖ ≤ 1 / 10) ∧
      (∃ L, ∃ g ∈ bernsteinFamily 2 L, ∀ x, ‖f x - g x‖ ≤ 1 / 10) ∧
      (∃ L, ∃ g ∈ denseMultiQubitFamily 2 L, ∀ x, ‖f x - g x‖ ≤ 1 / 10) ∧
      (∃ L, ∃ g ∈ condensedMultiQubitFamily 2 L, ∀ x, ‖f x - g x‖ ≤ 1 / 10) ∧
      (∃ K, ∃ g ∈ corAnalysisSet 2 K K, ∀ x, ‖f x - g x‖ ≤ 1 / 10) ∧
      (∃ L, ∃ g ∈ uatFamilyComplex 2 (fun t : ℝ ↦ Complex.exp (I * t)) L,
        ∀ x, ‖f x - g x‖ ≤ 1 / 10) := by
  have hσ : Continuous (fun t : ℝ ↦ Complex.exp (I * t)) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  refine ⟨testTarget2D, testTarget2D_mem.1, testTarget2D_mem.2, ?_, ?_,
    (isUniversalUniform_iff.mp (universal_tunable_reuploading 2)).2 _ testTarget2D_mem _
      (by norm_num),
    (isUniversalUniform_iff.mp (universal_multiFixed_halfPi 2)).2 _ testTarget2D_mem _
      (by norm_num),
    (isUniversalUniform_iff.mp (universal_multiQubit_bernstein 2)).2 _ testTarget2D_mem _
      (by norm_num),
    (isUniversalUniform_iff.mp (universal_multidimension 2)).2 _ testTarget2D_mem _
      (by norm_num),
    (isUniversalUniform_iff.mp (universal_multidimension2 (by norm_num : 2 ≤ 2))).2 _
      testTarget2D_mem _ (by norm_num),
    (isUniversalUniform_iff.mp (cor_analysis_universal 2)).2 _ testTarget2D_mem.1 _
      (by norm_num),
    (isUniversalUniform_iff.mp (uat_universal_complex 2 hσ (exp_I_discriminatory 2))).2 _
      testTarget2D_mem.1 _ (by norm_num)⟩
  · simp [testTarget2D, cubeZero_val, cubeBasis_val]
  · simp [testTarget2D, cubeBasis_val]

/-- Joint non-vacuity witness for univariate `L²`-universality (`universal_univariateFixed_pi`)
and quantitative one-gate synthesis (`cor_errors_gate_count`) on non-degenerate targets. -/
theorem nonvacuity_univariate_and_gate_count :
    (∃ L, ∃ g ∈ univariateFixedFamily Real.pi (2 * L),
      Real.sqrt (∫ x in Set.Icc (0 : ℝ) 1,
        ‖((x : ℂ) + I * ((1 - x : ℝ) : ℂ)) / 2 - g x‖ ^ 2) ≤ 1 / 10) ∧
    (∃ (C : ℝ), 0 < C ∧ ∃ (N : ℕ) (θ φ : Fin N → ℝ),
      (N : ℝ) ≤ C * (|(3 / 2 : ℝ)| + (1 / 10 : ℝ)⁻¹ ^ 2 * Real.log (2 + (1 / 10 : ℝ)⁻¹)) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        frobeniusNorm (oneGateBlock (Real.pi / 2) N θ φ x - rotZ ((3 / 2) * x)) ≤ 1 / 10) := by
  constructor
  · let f : ℝ → ℂ := fun x ↦ ((x : ℂ) + I * ((1 - x : ℝ) : ℂ)) / 2
    have hf_cont : Continuous f :=
      (Complex.continuous_ofReal.add (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id)))).div_const 2
    have hf_bd : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖f x‖ ^ 2 ≤ 1 := fun x hx ↦ by
      dsimp only [f]
      rw [norm_div, div_pow, Complex.norm_ofNat, Complex.sq_norm]
      simp [Complex.normSq_apply]
      nlinarith [hx.1, hx.2]
    have hf_mem : MemLp f 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      MemLp.of_bound hf_cont.aestronglyMeasurable 1
        (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ by
          have h := hf_bd x hx
          nlinarith [norm_nonneg (f x)])
    obtain ⟨L, g, hg, _, hle⟩ :=
      (isUniversalL2_iff.mp universal_univariateFixed_pi).2 f ⟨hf_mem, hf_bd⟩ (1 / 10)
        (by norm_num)
    exact ⟨L, g, hg, hle⟩
  · obtain ⟨C, hC, hgate⟩ := cor_errors_gate_count
    exact ⟨C, hC, hgate (3 / 2) (by norm_num) (by norm_num)⟩

end Papers.arxiv_2411_19152
