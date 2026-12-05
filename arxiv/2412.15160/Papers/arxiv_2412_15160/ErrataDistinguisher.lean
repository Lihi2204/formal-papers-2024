module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Couvreur, Rakhi Pratihar, Nihan
   Tanısalı, Ilaria Zappatore, "On the structure of the Schur squares of Twisted Generalized
   Reed-Solomon codes and application to cryptanalysis", arXiv:2412.15160 (v2),
   https://arxiv.org/abs/2412.15160v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15160.DistinguisherBounds

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Formalization Notes 2–5: Index Set, Shortened Bounds, and Distinguisher Range Counterexamples

Concrete counterexamples under standard Lean axioms for Items 2–5 of `arXiv:2412.15160v2`
(`One_file.tex:L315-318, L633-639, L845-855, L877-887, L931-936, L992-997`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_15160

open CodingTheory Polynomial TauCeti

section PrimeInstancesDistinguisher

local instance instFactPrimeElevenErrataDist : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance instFactPrimeThirteenErrataDist : Fact (Nat.Prime 13) := ⟨by decide⟩

/-! ### Item 2: Monomial-omitted subspace index set (`eq:monCod1Space`, `prop:TGRS=qGRS`) -/

section ErratumMonomialOmitIndex

/-- **Item 2 (`eq:monCod1Space`, `prop:TGRS=qGRS`, `One_file.tex:L315-318, L633-639`)**: defining
`\Monh{k}{\boldsymbol{h}}` using `i ∈ [n] \ {h_1, ..., h_ℓ}` (instead of
`{0, ..., k - 1} \ {h_1, ..., h_ℓ}`) omits `1 = X ^ 0` and falsely includes `X ^ i` for
`k ≤ i ≤ n`, as shown for `k = 3, n = 5, h = 1`. -/
theorem erratum_monCod1Space_index_set {F : Type*} [Field F] :
    let S : Submodule F F[X] :=
      Submodule.span F { p : F[X] | ∃ i ∈ Finset.Icc 1 5 \ {1}, p = (X : F[X]) ^ i }
    ((1 : F[X]) ∈ Polynomial.monomialOmit F 3 {1} ∧ (1 : F[X]) ∉ S) ∧
      ((X : F[X]) ^ 3 ∈ S ∧ (X : F[X]) ^ 3 ∉ Polynomial.monomialOmit F 3 {1}) ∧
      S ≠ Polynomial.monomialOmit F 3 {1} := by
  intro S
  have h1_mem : (1 : F[X]) ∈ Polynomial.monomialOmit F 3 {1} := by
    simpa using (Polynomial.X_pow_mem_monomialOmit_iff (R := F) (k := 3) (H := {1}) (j := 0)).mpr
      ⟨by decide, by simp⟩
  have h1_not_mem : (1 : F[X]) ∉ S := by
    intro hmem
    have hcoeff0 : ∀ q ∈ S, q.coeff 0 = 0 := by
      intro q hq
      refine Submodule.span_induction (fun p hp ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by simp [ha, hb])
        (fun c a _ ha ↦ by simp [ha]) hq
      rcases hp with ⟨i, hi, rfl⟩
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hi).1).1
      rw [Polynomial.coeff_X_pow]
      have hne : i ≠ 0 := by omega
      simp [hne.symm]
    have hc := hcoeff0 1 hmem
    simp at hc
  have hX3_mem : (X : F[X]) ^ 3 ∈ S :=
    Submodule.subset_span ⟨3, by decide, rfl⟩
  have hX3_not_mem : (X : F[X]) ^ 3 ∉ Polynomial.monomialOmit F 3 {1} := by
    rw [Polynomial.X_pow_mem_monomialOmit_iff]
    omega
  have hne : S ≠ Polynomial.monomialOmit F 3 {1} := fun heq ↦
    hX3_not_mem (heq ▸ hX3_mem)
  exact ⟨⟨h1_mem, h1_not_mem⟩, ⟨hX3_mem, hX3_not_mem⟩, hne⟩

end ErratumMonomialOmitIndex

/-! ### Item 3: Shortened qGRS Schur-square bound (`thm:dimCI2`, `One_file.tex:L845-855`) -/

section ErratumDimCI2

/-- Concrete `[9, 5]` `4`-TGRS code over `ZMod 11` exhibiting the missing `|I| ≤ k - ℓ`
condition in `thm:dimCI2` and `cor:sq_TGRS`. -/
def qgrs4ZMod11 : LinearCode (ZMod 11) (Fin 9) :=
  tgrsCode (fun i : Fin 9 ↦ (i : ZMod 11)) 1 (![0, 1, 2, 3] : Fin 4 → Fin 5)
    (![1, 2, 3, 4] : Fin 4 → ℕ) (![1, 1, 1, 1] : Fin 4 → ZMod 11)

/-- Defining presentation of `qgrs4ZMod11`. -/
theorem qgrs4ZMod11_def :
    qgrs4ZMod11 = tgrsCode (fun i : Fin 9 ↦ (i : ZMod 11)) 1 (![0, 1, 2, 3] : Fin 4 → Fin 5)
      (![1, 2, 3, 4] : Fin 4 → ℕ) (![1, 1, 1, 1] : Fin 4 → ZMod 11) := (rfl)

private theorem fin9_cast_zmod11_inj : Function.Injective (fun i : Fin 9 ↦ (i : ZMod 11)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> revert hij <;> decide

private theorem qgrs4ZMod11_isQuasiGRS :
    IsQuasiGRS (fun i : Fin 9 ↦ (i : ZMod 11)) 1 5 4 qgrs4ZMod11 := by
  rw [qgrs4ZMod11_def]
  exact isQuasiGRS_tgrsCode_of_injective fin9_cast_zmod11_inj 1 (k := 5) (by simp)
    (h := (![0, 1, 2, 3] : Fin 4 → Fin 5))
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide)
    (t := (![1, 2, 3, 4] : Fin 4 → ℕ))
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> revert hab <;> decide)
    (fun r ↦ by fin_cases r <;> decide)
    (fun r ↦ by fin_cases r <;> decide)
    (η := (![1, 1, 1, 1] : Fin 4 → ZMod 11)) (fun r ↦ by fin_cases r <;> decide)

private theorem qgrs4ZMod11_shorten_dim_and_sq :
    let I : Finset (Fin 9) := {0, 1, 2, 3}
    Module.finrank (ZMod 11) (shorten qgrs4ZMod11 {x | x ∉ I}) = 1 ∧
      Module.finrank (ZMod 11) (schurSquare (shorten qgrs4ZMod11 {x | x ∉ I})) = 1 := by
  intro I
  let s : Set (Fin 9) := {x | x ∉ I}
  let α : Fin 9 → ZMod 11 := fun i ↦ (i : ZMod 11)
  let h : Fin 4 → Fin 5 := ![0, 1, 2, 3]
  let t : Fin 4 → ℕ := ![1, 2, 3, 4]
  let η : Fin 4 → ZMod 11 := ![1, 1, 1, 1]
  let f₀ : Fin 5 → ZMod 11 := ![0, 3, 7, 1, 0]
  let y₀ : s → ZMod 11 := fun j ↦ (grsFullEvalLinearMap α 1 (tgrsTwistedPoly h t η f₀)) j.1
  have hy₀_zero : ∀ i ∈ I,
      grsFullEvalLinearMap α 1 (tgrsTwistedPoly h t η f₀) i = 0 := by
    intro i hi
    simp only [grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
      eval_tgrsTwistedPoly, α, h, t, η, f₀]
    fin_cases hi <;> decide
  have hy₀_mem : y₀ ∈ shorten qgrs4ZMod11 s := by
    rw [mem_shorten]
    refine ⟨grsFullEvalLinearMap α 1 (tgrsTwistedPoly h t η f₀), ?_, ?_, fun _ ↦ rfl⟩
    · rw [qgrs4ZMod11_def, mem_tgrsCode]
      exact ⟨f₀, rfl⟩
    · intro i hi
      exact hy₀_zero i (by simpa [s] using hi)
  have hy₀_ne : y₀ ≠ 0 := by
    intro hzero
    have h4 : y₀ ⟨4, by decide⟩ = 0 := congrFun hzero ⟨4, by decide⟩
    simp only [y₀, grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
      eval_tgrsTwistedPoly, α, h, t, η, f₀] at h4
    revert h4; decide
  have hsh_eq : shorten qgrs4ZMod11 s = Submodule.span (ZMod 11) {y₀} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hy₀_mem))
    intro y hy
    rw [mem_shorten] at hy
    obtain ⟨x, hxC, hx0, hxy⟩ := hy
    rw [qgrs4ZMod11_def, mem_tgrsCode] at hxC
    obtain ⟨f, hfx⟩ := hxC
    have hvan : ∀ i : Fin 9, i ∈ I →
        (tgrsTwistedPoly h t η f).eval (α i) = 0 := by
      intro i hi
      have hxi := hx0 i (by simpa [s] using hi)
      have hev := congrFun hfx i
      simpa [grsFullEvalLinearMap_apply, hxi] using hev
    have h_eval (i : Fin 9) :
        (tgrsTwistedPoly h t η f).eval (α i) =
          f 0 * (α i ^ 0 + α i ^ 5) + f 1 * (α i ^ 1 + α i ^ 6) +
          f 2 * (α i ^ 2 + α i ^ 7) + f 3 * (α i ^ 3 + α i ^ 8) + f 4 * α i ^ 4 := by
      simp only [eval_tgrsTwistedPoly, Fin.sum_univ_five, Fin.sum_univ_four]
      have hh0 : h 0 = 0 := by decide
      have hh1 : h 1 = 1 := by decide
      have hh2 : h 2 = 2 := by decide
      have hh3 : h 3 = 3 := by decide
      have ht0 : t 0 = 1 := by decide
      have ht1 : t 1 = 2 := by decide
      have ht2 : t 2 = 3 := by decide
      have ht3 : t 3 = 4 := by decide
      have hη0 : η 0 = 1 := by decide
      have hη1 : η 1 = 1 := by decide
      have hη2 : η 2 = 1 := by decide
      have hη3 : η 3 = 1 := by decide
      rw [hh0, hh1, hh2, hh3, ht0, ht1, ht2, ht3, hη0, hη1, hη2, hη3]
      change f 0 * α i ^ 0 + f 1 * α i ^ 1 + f 2 * α i ^ 2 + f 3 * α i ^ 3 + f 4 * α i ^ 4 +
          (1 * f 0 * α i ^ 5 + 1 * f 1 * α i ^ 6 + 1 * f 2 * α i ^ 7 +
            1 * f 3 * α i ^ 8) = _
      ring
    have h0 := hvan 0 (by decide)
    have h1 := hvan 1 (by decide)
    have h2 := hvan 2 (by decide)
    have h3 := hvan 3 (by decide)
    have hα0 : α 0 = 0 := by decide
    have hα1 : α 1 = 1 := by decide
    have hα2 : α 2 = 2 := by decide
    have hα3 : α 3 = 3 := by decide
    rw [h_eval 0, hα0] at h0
    rw [h_eval 1, hα1] at h1
    rw [h_eval 2, hα2] at h2
    rw [h_eval 3, hα3] at h3
    have hf0 : f 0 = 0 := by simpa using h0
    have h2_eval : f 4 * 5 = 0 := by
      have c0 : ((2 : ZMod 11) ^ 0 + (2 : ZMod 11) ^ 5) = 0 := by decide
      have c1 : ((2 : ZMod 11) ^ 1 + (2 : ZMod 11) ^ 6) = 0 := by decide
      have c2 : ((2 : ZMod 11) ^ 2 + (2 : ZMod 11) ^ 7) = 0 := by decide
      have c3 : ((2 : ZMod 11) ^ 3 + (2 : ZMod 11) ^ 8) = 0 := by decide
      have c4 : (2 : ZMod 11) ^ 4 = 5 := by decide
      rw [c0, c1, c2, c3, c4] at h2
      simpa using h2
    have hf4 : f 4 = 0 := (mul_eq_zero.mp h2_eval).resolve_right (by decide)
    have h1_eval : (2 : ZMod 11) * (f 1 + f 2 + f 3) = 0 := by
      have c1 : ((1 : ZMod 11) ^ 1 + (1 : ZMod 11) ^ 6) = 2 := by decide
      have c2 : ((1 : ZMod 11) ^ 2 + (1 : ZMod 11) ^ 7) = 2 := by decide
      have c3 : ((1 : ZMod 11) ^ 3 + (1 : ZMod 11) ^ 8) = 2 := by decide
      rw [hf0, hf4, zero_mul, zero_mul, zero_add, add_zero, c1, c2, c3] at h1
      calc
        (2 : ZMod 11) * (f 1 + f 2 + f 3) = f 1 * 2 + f 2 * 2 + f 3 * 2 := by ring
        _ = 0 := h1
    have hlin1 : f 1 + f 2 + f 3 = 0 :=
      (mul_eq_zero.mp h1_eval).resolve_left (by decide)
    have h3_eval : (6 : ZMod 11) * f 1 + 7 * f 2 + 10 * f 3 = 0 := by
      have c1 : ((3 : ZMod 11) ^ 1 + (3 : ZMod 11) ^ 6) = 6 := by decide
      have c2 : ((3 : ZMod 11) ^ 2 + (3 : ZMod 11) ^ 7) = 7 := by decide
      have c3 : ((3 : ZMod 11) ^ 3 + (3 : ZMod 11) ^ 8) = 10 := by decide
      rw [hf0, hf4, zero_mul, zero_mul, zero_add, add_zero, c1, c2, c3] at h3
      calc
        (6 : ZMod 11) * f 1 + 7 * f 2 + 10 * f 3 = f 1 * 6 + f 2 * 7 + f 3 * 10 := by ring
        _ = 0 := h3
    have h78 : (7 : ZMod 11) * f 1 + 8 * f 2 = 0 := by
      have hsum := congrArg₂ (· + ·) hlin1 h3_eval
      have h11 : (11 : ZMod 11) = 0 := by decide
      calc
        (7 : ZMod 11) * f 1 + 8 * f 2 =
            (f 1 + f 2 + f 3) + (6 * f 1 + 7 * f 2 + 10 * f 3) - 11 * f 3 := by ring
        _ = 0 + 0 - 0 * f 3 := by rw [hsum, h11]
        _ = 0 := by ring
    have hf1_f2 : f 1 = 2 * f 2 := by
      have h56 : (8 : ZMod 11) * 7 = 1 := by decide
      have h64 : (8 : ZMod 11) * 8 = 9 := by decide
      have h11a : (11 : ZMod 11) = 0 := by decide
      have hmul : (8 : ZMod 11) * (7 * f 1 + 8 * f 2) = 0 := by rw [h78, mul_zero]
      have hlin : f 1 + 9 * f 2 = 0 := by
        calc
          f 1 + 9 * f 2 = ((8 : ZMod 11) * 7) * f 1 + ((8 : ZMod 11) * 8) * f 2 := by
            rw [h56, h64, one_mul]
          _ = 8 * (7 * f 1 + 8 * f 2) := by ring
          _ = 0 := hmul
      calc
        f 1 = (f 1 + 9 * f 2) + 2 * f 2 - 11 * f 2 := by ring
        _ = 0 + 2 * f 2 - 0 * f 2 := by rw [hlin, h11a]
        _ = 2 * f 2 := by ring
    have hf2 : f 2 = 7 * f 3 := by
      have h31 : (3 : ZMod 11) * f 2 + f 3 = 0 := by
        calc
          (3 : ZMod 11) * f 2 + f 3 = (2 * f 2) + f 2 + f 3 := by ring
          _ = f 1 + f 2 + f 3 := by rw [hf1_f2]
          _ = 0 := hlin1
      have h22 : (22 : ZMod 11) = 0 := by decide
      calc
        f 2 = 22 * f 2 - 7 * (3 * f 2 + f 3) + 7 * f 3 := by ring
        _ = 0 - 0 + 7 * f 3 := by rw [h22, h31]; ring
        _ = 7 * f 3 := by ring
    have hf1 : f 1 = 3 * f 3 := by
      have h14 : (14 : ZMod 11) = 3 := by decide
      calc
        f 1 = 2 * f 2 := hf1_f2
        _ = 2 * (7 * f 3) := by rw [hf2]
        _ = 14 * f 3 := by ring
        _ = 3 * f 3 := by rw [h14]
    have hfeq : f = f 3 • f₀ := by
      ext j
      fin_cases j
      · simp [f₀, hf0]
      · simp [f₀, hf1]; ring
      · simp [f₀, hf2]; ring
      · simp [f₀]
      · simp [f₀, hf4]
    have hyeq : y = f 3 • y₀ := by
      ext j
      rw [← hxy j, ← hfx]
      nth_rw 1 [hfeq]
      rw [map_smul, map_smul]
      rfl
    rw [hyeq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hdim1 : Module.finrank (ZMod 11) (shorten qgrs4ZMod11 s) = 1 := by
    rw [hsh_eq]
    exact finrank_span_singleton hy₀_ne
  have hsq_eq : schurSquare (shorten qgrs4ZMod11 s) = Submodule.span (ZMod 11) {y₀ * y₀} := by
    refine le_antisymm ?_ ?_
    · rw [schurSquare_def, schurCode_def, Submodule.span_le]
      rintro _ ⟨a, ha, b, hb, rfl⟩
      rw [hsh_eq, Submodule.mem_span_singleton] at ha hb
      obtain ⟨ca, rfl⟩ := ha
      obtain ⟨cb, rfl⟩ := hb
      change (ca • y₀) * (cb • y₀) ∈ Submodule.span (ZMod 11) {y₀ * y₀}
      rw [Submodule.mem_span_singleton]
      refine ⟨ca * cb, ?_⟩
      ext j
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact mul_mem_schurSquare hy₀_mem hy₀_mem
  have hy₀sq_ne : y₀ * y₀ ≠ 0 := by
    intro hzero
    have h4 : y₀ ⟨4, by decide⟩ * y₀ ⟨4, by decide⟩ = 0 := congrFun hzero ⟨4, by decide⟩
    have hy4_ne : y₀ ⟨4, by decide⟩ ≠ 0 := by
      simp only [y₀, grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
        eval_tgrsTwistedPoly, α, h, t, η, f₀]
      decide
    exact hy4_ne (mul_self_eq_zero.mp h4)
  have hdim_sq : Module.finrank (ZMod 11) (schurSquare (shorten qgrs4ZMod11 s)) = 1 := by
    rw [hsq_eq]
    exact finrank_span_singleton hy₀sq_ne
  exact ⟨hdim1, hdim_sq⟩

/-- **Item 3 (`thm:dimCI2`, `One_file.tex:L845-855`)**: for the `[9, 5]` `4`-qGRS code
`qgrs4ZMod11` over `ZMod 11` and `I = {0, 1, 2, 3}` (`|I| = 4 < 5`), we have `dim C_I = 5 - 4 = 1`
and `dim C_I^2 = 1`, yet the first literal bound of `thm:dimCI2` evaluates in `ℤ` to `-1 < 1`
because the proof's monotonicity step requires `|I| ≤ k - ℓ`. -/
theorem erratum_thm_dimCI2_missing_bound :
    let C := qgrs4ZMod11
    let I : Finset (Fin 9) := {0, 1, 2, 3}
    IsQuasiGRS (fun i : Fin 9 ↦ (i : ZMod 11)) 1 5 4 C ∧
      Module.finrank (ZMod 11) C = 5 ∧
      I.card = 4 ∧ I.card < 5 ∧
      Module.finrank (ZMod 11) (shorten C {x | x ∉ I}) = 5 - I.card ∧
      Module.finrank (ZMod 11) (schurSquare (shorten C {x | x ∉ I})) = 1 ∧
      ((4 + 2 : ℤ) * ((5 : ℤ) - (I.card : ℤ)) - 1 - (4 : ℤ) * (4 - 1) / 2 = -1 ∧
        ((4 + 2 : ℤ) * ((5 : ℤ) - (I.card : ℤ)) - 1 - (4 : ℤ) * (4 - 1) / 2) <
          (Module.finrank (ZMod 11) (schurSquare (shorten C {x | x ∉ I})) : ℤ)) := by
  intro C I
  have hq : IsQuasiGRS (fun i : Fin 9 ↦ (i : ZMod 11)) 1 5 4 C := qgrs4ZMod11_isQuasiGRS
  have hdimC : Module.finrank (ZMod 11) C = 5 :=
    hq.finrank_eq fin9_cast_zmod11_inj (by simp)
  have hIcard : I.card = 4 := by decide
  obtain ⟨hdimI, hdimSq⟩ := qgrs4ZMod11_shorten_dim_and_sq
  refine ⟨hq, hdimC, hIcard, by omega, ?_, hdimSq, ?_⟩
  · change Module.finrank (ZMod 11) (shorten qgrs4ZMod11 {x | x ∉ I}) = 5 - I.card
    rw [hdimI, hIcard]
  · change (4 + 2 : ℤ) * ((5 : ℤ) - (I.card : ℤ)) - 1 - (4 : ℤ) * (4 - 1) / 2 = -1 ∧
      ((4 + 2 : ℤ) * ((5 : ℤ) - (I.card : ℤ)) - 1 - (4 : ℤ) * (4 - 1) / 2) <
        (Module.finrank (ZMod 11) (schurSquare (shorten qgrs4ZMod11 {x | x ∉ I})) : ℤ)
    rw [hIcard, hdimSq]
    norm_num

end ErratumDimCI2

/-! ### Item 4: Shortened TGRS Schur-square corollary (`cor:sq_TGRS`, `One_file.tex:L877-887`) -/

section ErratumCorSqTGRS

/-- **Item 4 (`cor:sq_TGRS`, `One_file.tex:L877-887`)**: even under §4's standing
assumption `dim C_I = k - |I|`, the `[9, 5]` `4`-TGRS code `qgrs4ZMod11` over `ZMod 11` shortened
at `I = {0, 1, 2, 3}` (`|I| = 4`, omitting `|I| ≤ k - ℓ`) has `dim C_I = 1` and `dim C_I^2 = 1`,
while the first bound of `cor:sq_TGRS` evaluates to `-1 < 1` in `ℤ`. -/
theorem erratum_cor_sq_TGRS_missing_bound :
    let C := qgrs4ZMod11
    let I : Finset (Fin 9) := {0, 1, 2, 3}
    IsQuasiGRS (fun i : Fin 9 ↦ (i : ZMod 11)) 1 5 4 C ∧
      I.card = 4 ∧ I.card < 5 ∧
      Module.finrank (ZMod 11) (shorten C {x | x ∉ I}) = 5 - I.card ∧
      Module.finrank (ZMod 11) (schurSquare (shorten C {x | x ∉ I})) = 1 ∧
      ((4 + 2 : ℤ) * ((5 : ℤ) - (I.card : ℤ)) - 1 - (4 : ℤ) * (4 - 1) / 2 = -1 ∧
        ((4 + 2 : ℤ) * ((5 : ℤ) - (I.card : ℤ)) - 1 - (4 : ℤ) * (4 - 1) / 2) <
          (Module.finrank (ZMod 11) (schurSquare (shorten C {x | x ∉ I})) : ℤ)) :=
  let h := erratum_thm_dimCI2_missing_bound
  ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

end ErratumCorSqTGRS

/-! ### Item 5: Distinguisher parameter ranges (`One_file.tex:L931-936, L992-997`) -/

section ErratumDistinguisherRange

/-- **Item 5a (`One_file.tex:L931-936`, `eq:simple_a` at `L923-925`)**: at `ℓ = 1, k = 4, n = 12`,
both `k ≤ n / 2` and `n - k = (3 / 2) ℓ^2 + (5 / 2) ℓ + 4 = 8` hold, yet no `a < 4` satisfies the
distinguishability bound `(1 + 2)(4 - a) - 1 < min (12 - a) ((4 - a + 1).choose 2)`. -/
theorem erratum_distinguisher_range_arith :
    4 ≤ 12 / 2 ∧
      ((12 - 4 : ℕ) : ℚ) = (3 / 2 : ℚ) * 1 ^ 2 + (5 / 2 : ℚ) * 1 + 4 ∧
      ∀ a < 4, ¬ ((1 + 2) * (4 - a) - 1 < min (12 - a) ((4 - a + 1).choose 2)) := by
  refine ⟨by decide, by norm_num, fun a ha ↦ ?_⟩
  interval_cases a <;> decide

/-- **Item 5b (`One_file.tex:L931-936`, `eq:simple_a` at `L923-925`)**: even when
`2 * (ℓ + 2) ≤ k` also holds (`ℓ = 1`, `k = 6`, `n = 14`, so `k ≤ n / 2` and
`n - k = 8 = (3 / 2) ℓ^2 + (5 / 2) ℓ + 4`), still no `a < 6` satisfies
`(1 + 2)(6 - a) - 1 < min (14 - a) ((6 - a + 1).choose 2)`, refuting the coefficient `5 / 2`
(which should be `13 / 2`, giving `12` at `ℓ = 1`). -/
theorem erratum_distinguisher_range_arith_ge :
    2 * (1 + 2) ≤ 6 ∧ 6 ≤ 14 / 2 ∧
      ((14 - 6 : ℕ) : ℚ) = (3 / 2 : ℚ) * 1 ^ 2 + (5 / 2 : ℚ) * 1 + 4 ∧
      ∀ a < 6, ¬ ((1 + 2) * (6 - a) - 1 < min (14 - a) ((6 - a + 1).choose 2)) := by
  refine ⟨by decide, by decide, by norm_num, fun a ha ↦ ?_⟩
  interval_cases a <;> decide

private theorem one_twist_k2_not_distinguishable {F : Type*} [Field F] {n : ℕ} (hn7 : 7 ≤ n)
    {α : Fin n → F} (hα : Function.Injective α) :
    let C := trsCode α (![0] : Fin 1 → Fin 2) (![2] : Fin 1 → ℕ) (![1] : Fin 1 → F)
    IsQuasiGRS α 1 2 1 C ∧ Module.finrank F C = 2 ∧
      ∀ I : Finset (Fin n), I.card < 2 →
        ¬ (Module.finrank F (schurSquare (shorten C {x | x ∉ I})) <
          min (n - I.card) ((Module.finrank F (shorten C {x | x ∉ I}) + 1).choose 2)) := by
  intro C
  have hq : IsQuasiGRS α 1 2 1 C := by
    dsimp only [C]
    rw [trsCode_def]
    exact isQuasiGRS_tgrsCode_of_injective hα 1 (k := 2) (by simp; omega)
      (h := (![0] : Fin 1 → Fin 2)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (t := (![2] : Fin 1 → ℕ)) (fun _ _ _ ↦ Subsingleton.elim _ _)
      (fun r ↦ by fin_cases r; decide)
      (fun r ↦ by fin_cases r; simp only [Fintype.card_fin]; change 2 ≤ n - 2; omega)
      (η := (![1] : Fin 1 → F)) (fun r ↦ by fin_cases r; exact one_ne_zero)
  have hdimC : Module.finrank F C = 2 := by
    simpa [Fintype.card_fin] using hq.finrank_eq hα (by simp; omega)
  refine ⟨hq, hdimC, fun I hI ↦ ?_⟩
  let s : Set (Fin n) := {x | x ∉ I}
  let p₀ : F[X] := 1 + (X : F[X]) ^ 3
  let p₁ : F[X] := X
  have hp₀_mem : p₀ ∈ tgrsPolySubspace (![0] : Fin 1 → Fin 2) ![2] (![1] : Fin 1 → F) := by
    rw [mem_tgrsPolySubspace]
    refine ⟨![1, 0], ?_⟩
    rw [tgrsTwistedPoly_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [p₀, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hp₁_mem : p₁ ∈ tgrsPolySubspace (![0] : Fin 1 → Fin 2) ![2] (![1] : Fin 1 → F) := by
    rw [mem_tgrsPolySubspace]
    refine ⟨![0, 1], ?_⟩
    rw [tgrsTwistedPoly_apply, Fin.sum_univ_two, Fin.sum_univ_one]
    simp [p₁, ← Polynomial.C_mul_X_pow_eq_monomial]
  have hp₀_deg : p₀ ∈ Polynomial.degreeLT F 4 := by
    rw [Polynomial.mem_degreeLT]
    exact (Polynomial.degree_add_le _ _).trans_lt (max_lt
      (Polynomial.degree_one_le.trans_lt (by norm_num))
      (by rw [Polynomial.degree_X_pow]; norm_num))
  have hp₁_deg : p₁ ∈ Polynomial.degreeLT F 4 := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_X]
    norm_num
  have h4n : Polynomial.degreeLT F 4 ≤ Polynomial.degreeLT F (Fintype.card (Fin n)) :=
    Polynomial.degreeLT_mono (by simp; omega)
  have h7n : Polynomial.degreeLT F 7 ≤ Polynomial.degreeLT F (Fintype.card (Fin n)) :=
    Polynomial.degreeLT_mono (by simp; omega)
  have hI_cases : I.card = 0 ∨ I.card = 1 := by omega
  rcases hI_cases with hI0 | hI1
  · have hIempty : I = ∅ := Finset.card_eq_zero.mp hI0
    let w₀ : s → F := fun j ↦ (grsFullEvalLinearMap α 1 p₀) j.1
    let w₁ : s → F := fun j ↦ (grsFullEvalLinearMap α 1 p₁) j.1
    have hw₀_mem : w₀ ∈ shorten C s := by
      rw [mem_shorten]
      refine ⟨grsFullEvalLinearMap α 1 p₀, ?_, ?_, fun _ ↦ rfl⟩
      · dsimp only [C]; rw [trsCode_def, tgrsCode_def]; exact Submodule.mem_map_of_mem hp₀_mem
      · intro i hi; simp [s, hIempty] at hi
    have hw₁_mem : w₁ ∈ shorten C s := by
      rw [mem_shorten]
      refine ⟨grsFullEvalLinearMap α 1 p₁, ?_, ?_, fun _ ↦ rfl⟩
      · dsimp only [C]; rw [trsCode_def, tgrsCode_def]; exact Submodule.mem_map_of_mem hp₁_mem
      · intro i hi; simp [s, hIempty] at hi
    have hw_li : LinearIndependent F ![w₀, w₁] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let q : F[X] := c 0 • p₀ + c 1 • p₁
      have hq_deg : q ∈ Polynomial.degreeLT F 4 :=
        Submodule.add_mem _ (Submodule.smul_mem _ _ hp₀_deg)
          (Submodule.smul_mem _ _ hp₁_deg)
      have hev_q : grsFullEvalLinearMap α 1 q = 0 := by
        ext i
        have hi : i ∈ s := by simp [s, hIempty]
        have hci := congrFun hc ⟨i, hi⟩
        simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w₀, w₁,
          grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul, q,
          Polynomial.eval_add, Polynomial.eval_smul] at hci ⊢
        exact hci
      have hq0 : q = 0 :=
        injectiveOn_degreeLT_grsFullEvalLinearMap hα 1 (h4n hq_deg) (Submodule.zero_mem _)
          (by simpa using hev_q)
      have hc0 : c 0 = 0 := by
        simpa [q, p₀, p₁, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] using
          congrArg (fun r : F[X] ↦ r.coeff 0) hq0
      have hc1 : c 1 = 0 := by
        simpa [q, p₀, p₁, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow] using
          congrArg (fun r : F[X] ↦ r.coeff 1) hq0
      intro j; fin_cases j <;> assumption
    have hdimI_le : Module.finrank F (shorten C s) ≤ 2 :=
      (finrank_shorten_le C s).trans_eq hdimC
    have hdimI_ge : 2 ≤ Module.finrank F (shorten C s) := by
      have hsp : Submodule.span F (Set.range ![w₀, w₁]) ≤ shorten C s := by
        rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
      have hdim_sp : Module.finrank F (Submodule.span F (Set.range ![w₀, w₁])) = 2 := by
        rw [finrank_span_eq_card hw_li, Fintype.card_fin]
      exact hdim_sp ▸ Submodule.finrank_mono hsp
    have hdimI : Module.finrank F (shorten C s) = 2 := le_antisymm hdimI_le hdimI_ge
    have hsq_li : LinearIndependent F ![w₁ * w₁, w₀ * w₁, w₀ * w₀] := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      let q : F[X] := c 0 • (p₁ * p₁) + c 1 • (p₀ * p₁) + c 2 • (p₀ * p₀)
      have hd0 : p₀.degree ≤ (3 : ℕ) :=
        (Polynomial.degree_add_le _ _).trans
          (max_le (Polynomial.degree_one_le.trans (Nat.cast_le.mpr (by decide)))
            (Polynomial.degree_X_pow_le 3))
      have hd1 : p₁.degree ≤ (1 : ℕ) := Polynomial.degree_X_le
      have hp00 : p₀ * p₀ ∈ Polynomial.degreeLT F 7 := by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_mul_le _ _).trans_lt (by
          calc
            p₀.degree + p₀.degree ≤ (3 : ℕ) + (3 : ℕ) := add_le_add hd0 hd0
            _ < (7 : ℕ) := by rw [← Nat.cast_add, Nat.cast_lt]; decide)
      have hp01 : p₀ * p₁ ∈ Polynomial.degreeLT F 7 := by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_mul_le _ _).trans_lt (by
          calc
            p₀.degree + p₁.degree ≤ (3 : ℕ) + (1 : ℕ) := add_le_add hd0 hd1
            _ < (7 : ℕ) := by rw [← Nat.cast_add, Nat.cast_lt]; decide)
      have hp11 : p₁ * p₁ ∈ Polynomial.degreeLT F 7 := by
        rw [Polynomial.mem_degreeLT]
        exact (Polynomial.degree_mul_le _ _).trans_lt (by
          calc
            p₁.degree + p₁.degree ≤ (1 : ℕ) + (1 : ℕ) := add_le_add hd1 hd1
            _ < (7 : ℕ) := by rw [← Nat.cast_add, Nat.cast_lt]; decide)
      have hq_deg : q ∈ Polynomial.degreeLT F 7 :=
        Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ hp11)
          (Submodule.smul_mem _ _ hp01)) (Submodule.smul_mem _ _ hp00)
      have hev_q : grsFullEvalLinearMap α 1 q = 0 := by
        ext i
        have hi : i ∈ s := by simp [s, hIempty]
        have hci := congrFun hc ⟨i, hi⟩
        simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
          Pi.zero_apply, w₀, w₁, grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one,
          one_mul, q, Polynomial.eval_add, Polynomial.eval_smul, Polynomial.eval_mul] at hci ⊢
        exact hci
      have hq0 : q = 0 :=
        injectiveOn_degreeLT_grsFullEvalLinearMap hα 1 (h7n hq_deg) (Submodule.zero_mem _)
          (by simpa using hev_q)
      have hq_exp :
          q = Polynomial.C (c 2) + Polynomial.C (c 1) * X + Polynomial.C (c 0) * X ^ 2 +
            Polynomial.C (2 * c 2) * X ^ 3 + Polynomial.C (c 1) * X ^ 4 +
            Polynomial.C (c 2) * X ^ 6 := by
        simp only [q, p₀, p₁, Polynomial.smul_eq_C_mul, map_mul, map_ofNat]
        ring
      have hc2 : c 2 = 0 := by
        have hcoeff0 := congrArg (fun r : F[X] ↦ r.coeff 0) (hq_exp ▸ hq0)
        simpa [-map_mul, Polynomial.coeff_C, Polynomial.coeff_X,
          Polynomial.coeff_X_pow] using hcoeff0
      have hc1 : c 1 = 0 := by
        have hcoeff1 := congrArg (fun r : F[X] ↦ r.coeff 1) (hq_exp ▸ hq0)
        simpa [-map_mul, Polynomial.coeff_C, Polynomial.coeff_X_pow] using hcoeff1
      have hc0 : c 0 = 0 := by
        have hcoeff2 := congrArg (fun r : F[X] ↦ r.coeff 2) (hq_exp ▸ hq0)
        simpa [-map_mul, Polynomial.coeff_X_pow] using hcoeff2
      intro j; fin_cases j <;> assumption
    have hsq_ge : 3 ≤ Module.finrank F (schurSquare (shorten C s)) := by
      have hsp :
          Submodule.span F (Set.range ![w₁ * w₁, w₀ * w₁, w₀ * w₀]) ≤
            schurSquare (shorten C s) := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact mul_mem_schurSquare hw₁_mem hw₁_mem
        · exact mul_mem_schurSquare hw₀_mem hw₁_mem
        · exact mul_mem_schurSquare hw₀_mem hw₀_mem
      have hdim_sp :
          Module.finrank F (Submodule.span F (Set.range ![w₁ * w₁, w₀ * w₁, w₀ * w₀])) = 3 := by
        rw [finrank_span_eq_card hsq_li, Fintype.card_fin]
      exact hdim_sp ▸ Submodule.finrank_mono hsp
    change ¬ (Module.finrank F (schurSquare (shorten C s)) <
      min (n - I.card) ((Module.finrank F (shorten C s) + 1).choose 2))
    rw [hI0, hdimI]
    have hch : (2 + 1).choose 2 = 3 := by decide
    rw [hch]
    exact not_lt.mpr ((Nat.min_le_right _ _).trans hsq_ge)
  · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hI1
    let a₀ : F := p₀.eval (α i₀)
    let a₁ : F := p₁.eval (α i₀)
    let p : F[X] := a₀ • p₁ - a₁ • p₀
    have hp_mem : p ∈ tgrsPolySubspace (![0] : Fin 1 → Fin 2) ![2] (![1] : Fin 1 → F) :=
      Submodule.sub_mem _ (Submodule.smul_mem _ a₀ hp₁_mem)
        (Submodule.smul_mem _ a₁ hp₀_mem)
    have hp_deg : p ∈ Polynomial.degreeLT F 4 :=
      Submodule.sub_mem _ (Submodule.smul_mem _ a₀ hp₁_deg)
        (Submodule.smul_mem _ a₁ hp₀_deg)
    have hp_ne : p ≠ 0 := by
      intro hp0
      have hc0 := congrArg (fun r : F[X] ↦ r.coeff 0) hp0
      have hc1 := congrArg (fun r : F[X] ↦ r.coeff 1) hp0
      have ha1 : a₁ = 0 := by
        simpa [p, p₀, p₁, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_X_pow] using hc0
      have ha0 : a₀ = 0 := by
        simpa [p, p₀, p₁, Polynomial.coeff_one, Polynomial.coeff_X,
          Polynomial.coeff_X_pow] using hc1
      have hα0 : α i₀ = 0 := by simpa [a₁, p₁] using ha1
      have h10 : (1 : F) = 0 := by
        simp [a₀, p₀, hα0] at ha0
      exact one_ne_zero h10
    let w : s → F := fun j ↦ (grsFullEvalLinearMap α 1 p) j.1
    have hw_mem : w ∈ shorten C s := by
      rw [mem_shorten]
      refine ⟨grsFullEvalLinearMap α 1 p, ?_, ?_, fun _ ↦ rfl⟩
      · dsimp only [C]; rw [trsCode_def, tgrsCode_def]; exact Submodule.mem_map_of_mem hp_mem
      · intro i hi
        have hii : i = i₀ := by simpa [s] using hi
        subst hii
        simp only [grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
          p, a₀, a₁, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]
        ring
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hev0 : grsFullEvalLinearMap α 1 p = 0 := by
        ext i
        by_cases hii : i = i₀
        · subst hii
          simp only [grsFullEvalLinearMap_apply, Pi.one_apply, Units.val_one, one_mul,
            Pi.zero_apply, p, a₀, a₁, Polynomial.eval_sub, Polynomial.eval_smul, smul_eq_mul]
          ring
        · have his : i ∈ s := by simp [s, hii]
          exact congrFun hw0 ⟨i, his⟩
      have hp0 : p = 0 :=
        injectiveOn_degreeLT_grsFullEvalLinearMap hα 1 (h4n hp_deg) (Submodule.zero_mem _)
          (by simpa using hev0)
      exact hp_ne hp0
    have hwsq_ne : w * w ≠ 0 := by
      intro hsq0
      apply hw_ne
      ext j
      exact mul_self_eq_zero.mp (congrFun hsq0 j)
    have hsq_ge : 1 ≤ Module.finrank F (schurSquare (shorten C s)) := by
      have hsp : Submodule.span F {w * w} ≤ schurSquare (shorten C s) := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact mul_mem_schurSquare hw_mem hw_mem
      have hdim_sp : Module.finrank F (Submodule.span F {w * w}) = 1 :=
        finrank_span_singleton hwsq_ne
      exact hdim_sp ▸ Submodule.finrank_mono hsp
    have hpunc_ne : puncture C sᶜ ≠ ⊥ := by
      intro hbot
      by_cases hα0 : α i₀ = 0
      · have hx : grsFullEvalLinearMap α 1 p₀ ∈ C := by
          dsimp only [C]; rw [trsCode_def, tgrsCode_def]; exact Submodule.mem_map_of_mem hp₀_mem
        have hm : (fun j : ↥sᶜ ↦ (grsFullEvalLinearMap α 1 p₀) j.1) ∈ puncture C sᶜ :=
          mem_puncture.mpr ⟨_, hx, fun _ ↦ rfl⟩
        rw [hbot, Submodule.mem_bot] at hm
        have hval := congrFun hm ⟨i₀, by simp [s]⟩
        simp [p₀, hα0] at hval
      · have hx : grsFullEvalLinearMap α 1 p₁ ∈ C := by
          dsimp only [C]; rw [trsCode_def, tgrsCode_def]; exact Submodule.mem_map_of_mem hp₁_mem
        have hm : (fun j : ↥sᶜ ↦ (grsFullEvalLinearMap α 1 p₁) j.1) ∈ puncture C sᶜ :=
          mem_puncture.mpr ⟨_, hx, fun _ ↦ rfl⟩
        rw [hbot, Submodule.mem_bot] at hm
        have hval := congrFun hm ⟨i₀, by simp [s]⟩
        simp [p₁, hα0] at hval
    have hpunc_pos : 1 ≤ Module.finrank F (puncture C sᶜ) :=
      Nat.pos_of_ne_zero fun h0 ↦ hpunc_ne (Submodule.finrank_eq_zero.mp h0)
    have hrn := finrank_shorten_add_finrank_puncture_compl C s
    rw [hdimC] at hrn
    have hdimI_le : Module.finrank F (shorten C s) ≤ 1 := by omega
    have hdimI_ge : 1 ≤ Module.finrank F (shorten C s) := by
      have hne : shorten C s ≠ ⊥ := fun hbot ↦ hw_ne (by simpa [hbot] using hw_mem)
      exact Nat.pos_of_ne_zero fun h0 ↦ hne (Submodule.finrank_eq_zero.mp h0)
    have hdimI : Module.finrank F (shorten C s) = 1 := le_antisymm hdimI_le hdimI_ge
    change ¬ (Module.finrank F (schurSquare (shorten C s)) <
      min (n - ({i₀} : Finset (Fin n)).card)
        ((Module.finrank F (shorten C s) + 1).choose 2))
    rw [hdimI]
    have hch : (1 + 1).choose 2 = 1 := by decide
    rw [hch]
    exact not_lt.mpr ((Nat.min_le_right _ _).trans hsq_ge)

/-- **Item 5c (`One_file.tex:L931-936`)**: the concrete `[10, 2]` `1`-TGRS code over `ZMod 11`
(`h = ![0], t = ![2], η = ![1]`) satisfies `k = 2 ≤ 10 / 2` and
`n - k = 8 = (3/2) 1^2 + (5/2) 1 + 4`, yet no shortening subset `I` with `|I| < 2` achieves
`dim C_I^2 < min (10 - |I|) ((dim C_I + 1).choose 2)`. -/
theorem erratum_distinguisher_range_code :
    let α : Fin 10 → ZMod 11 := fun i ↦ (i : ZMod 11)
    let C := trsCode α (![0] : Fin 1 → Fin 2) (![2] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 11)
    Function.Injective α ∧
      IsQuasiGRS α 1 2 1 C ∧ Module.finrank (ZMod 11) C = 2 ∧
      2 ≤ 10 / 2 ∧
      ((10 - 2 : ℕ) : ℚ) = (3 / 2 : ℚ) * 1 ^ 2 + (5 / 2 : ℚ) * 1 + 4 ∧
      ∀ I : Finset (Fin 10), I.card < 2 →
        ¬ (Module.finrank (ZMod 11) (schurSquare (shorten C {x | x ∉ I})) <
          min (10 - I.card)
            ((Module.finrank (ZMod 11) (shorten C {x | x ∉ I}) + 1).choose 2)) := by
  intro α C
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  obtain ⟨hq, hdim, hnodist⟩ := one_twist_k2_not_distinguishable (by decide) hα
  exact ⟨hα, hq, hdim, by decide, by norm_num, hnodist⟩

/-- **Item 5d (`One_file.tex:L992-997`)**: the concrete `[12, 2]` `1`-TGRS code over `ZMod 13`
(`h = ![0], t = ![2], η = ![1]`) satisfies `n - k = 10` and `k ≤ n / 2`, yet `k = 2 < 5` fails the
`1`-twist distinguishability range for every `I` with `|I| < 2`. -/
theorem erratum_one_twist_range_small_k :
    let α : Fin 12 → ZMod 13 := fun i ↦ (i : ZMod 13)
    let C := trsCode α (![0] : Fin 1 → Fin 2) (![2] : Fin 1 → ℕ) (![1] : Fin 1 → ZMod 13)
    Function.Injective α ∧
      IsQuasiGRS α 1 2 1 C ∧ Module.finrank (ZMod 13) C = 2 ∧
      2 ≤ 12 / 2 ∧ 12 - 2 = 10 ∧ 2 < 5 ∧
      ∀ I : Finset (Fin 12), I.card < 2 →
        ¬ (Module.finrank (ZMod 13) (schurSquare (shorten C {x | x ∉ I})) <
          min (12 - I.card)
            ((Module.finrank (ZMod 13) (shorten C {x | x ∉ I}) + 1).choose 2)) := by
  intro α C
  have hα : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> revert hij <;> decide
  obtain ⟨hq, hdim, hnodist⟩ := one_twist_k2_not_distinguishable (by decide) hα
  exact ⟨hα, hq, hdim, by decide, by decide, by decide, hnodist⟩

end ErratumDistinguisherRange

end PrimeInstancesDistinguisher

end Papers.arxiv_2412_15160
