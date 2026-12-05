module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renata Kallosh, Andrei Linde, "Landscape of
   Modular Cosmology", arXiv:2411.07552 (v1), https://arxiv.org/abs/2411.07552. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.Modular
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import TauCeti.NumberTheory.Modular.Generators
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import PaperLib.NumberTheory.Modular.FreeProduct

/-!
# Modular Group Generators, Fundamental Domain, and Word Representations

Formalization of Section 2 (`MM01111.tex`, lines 234–281) of *Landscape of Modular Cosmology*
(`arXiv:2411.07552v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* Fundamental domain characterization and modular tessellation:
  `mem_fundamentalDomain_iff`, `mem_fundamentalDomain_normSq_iff`,
  `mem_openFundamentalDomain_iff`, `iUnion_smul_fd_eq_univ`, `disjoint_fdo_smul_fd`,
  `disjoint_smul_fdo`, `reflection_J_mem_fd_iff`.
* Paper generators `U`, `V`, `P = VU`:
  `modU`, `modV`, `modP`, `modP_eq_R`, `modU_coe`, `modV_coe`, `modP_coe`, `modP_sq_coe`,
  `modU_smul`, `modU_zpow_smul`, `modV_smul`, `modP_smul`, `modP_sq_smul`, `modV_sq`,
  `modV_pow_four`, `modP_pow_three`, `modP_pow_six`.
* Rankin's unique word representation `T[r, p₀, ..., pₙ]`:
  `IsRankinTuple`, `rankinWord`, `exists_rankinWord`, `rankinWord_injective`,
  `existsUnique_rankinWord`, `rankinWord_smul_eq`.
* Non-unique generator words `T[q₀; q₁, ..., qₙ]`:
  `wordSL2Z`, `wordSL2Z_append_add`, `wordSL2Z_append_zero`, `exists_wordSL2Z_eq`,
  `wordSL2Z_nonunique`, `wordSL2Z_smul_eq`.
-/

public section

namespace Papers.arxiv_2411_07552

open UpperHalfPlane
open scoped MatrixGroups Modular Pointwise

section FundamentalDomain

/-- Membership characterization for the canonical fundamental domain `ModularGroup.fd`
matching `1 ≤ ‖(τ : ℂ)‖` and `|τ.re| ≤ 1 / 2`. -/
theorem mem_fundamentalDomain_iff (τ : ℍ) :
    τ ∈ ModularGroup.fd ↔ 1 ≤ ‖(τ : ℂ)‖ ∧ |τ.re| ≤ 1 / 2 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨Complex.one_le_normSq_iff.mp h1, h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨Complex.one_le_normSq_iff.mpr h1, h2⟩⟩

/-- Squared-norm characterization for membership in `ModularGroup.fd`. -/
theorem mem_fundamentalDomain_normSq_iff (τ : ℍ) :
    τ ∈ ModularGroup.fd ↔ 1 ≤ Complex.normSq (τ : ℂ) ∧ |τ.re| ≤ 1 / 2 :=
  Iff.rfl

/-- Membership characterization for the open fundamental domain `ModularGroup.fdo`
matching `1 < ‖(τ : ℂ)‖` and `|τ.re| < 1 / 2`. -/
theorem mem_openFundamentalDomain_iff (τ : ℍ) :
    τ ∈ ModularGroup.fdo ↔ 1 < ‖(τ : ℂ)‖ ∧ |τ.re| < 1 / 2 :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨Complex.one_lt_normSq_iff.mp h1, h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨Complex.one_lt_normSq_iff.mpr h1, h2⟩⟩

/-- The `SL(2, ℤ)`-translates of the fundamental domain `ModularGroup.fd` cover the entire
upper half-plane `ℍ`. -/
theorem iUnion_smul_fd_eq_univ : ⋃ γ : SL(2, ℤ), γ • ModularGroup.fd = Set.univ := by
  ext τ
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_smul_mem_fd τ
  exact ⟨γ⁻¹, γ • τ, hγ, inv_smul_smul γ τ⟩

/-- The open fundamental domain `ModularGroup.fdo` is disjoint from `γ • ModularGroup.fd`
whenever `γ ≠ ±1`. -/
theorem disjoint_fdo_smul_fd {γ : SL(2, ℤ)} (h1 : γ ≠ 1) (hneg : γ ≠ -1) :
    Disjoint ModularGroup.fdo (γ • ModularGroup.fd) := by
  rw [Set.disjoint_left]
  rintro τ hτ ⟨z, hz, rfl⟩
  have hmem : γ⁻¹ • (γ • z) ∈ ModularGroup.fd := by rwa [inv_smul_smul]
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd hτ hmem with heq | heq
  · exact h1 (inv_eq_one.mp heq)
  · exact hneg (inv_injective (by simpa using heq))

/-- Two translates `γ₁ • ModularGroup.fdo` and `γ₂ • ModularGroup.fdo` are disjoint whenever
`γ₁ ≠ ±γ₂`. -/
theorem disjoint_smul_fdo {γ₁ γ₂ : SL(2, ℤ)} (h1 : γ₁ ≠ γ₂) (hneg : γ₁ ≠ -γ₂) :
    Disjoint (γ₁ • ModularGroup.fdo) (γ₂ • ModularGroup.fdo) := by
  rw [Set.disjoint_left]
  rintro _ ⟨τ₁, hτ₁, rfl⟩ ⟨τ₂, hτ₂, hEq⟩
  have hEq' : γ₂ • τ₂ = γ₁ • τ₁ := hEq
  have hmem : (γ₂⁻¹ * γ₁) • τ₁ ∈ ModularGroup.fdo := by
    rw [mul_smul, ← hEq', inv_smul_smul]
    exact hτ₂
  rcases ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fdo hτ₁ hmem with heq | heq
  · exact h1 (eq_of_inv_mul_eq_one heq).symm
  · exact hneg (by
      calc
        γ₁ = γ₂ * (γ₂⁻¹ * γ₁) := by simp
        _ = γ₂ * (-1 : SL(2, ℤ)) := by rw [heq]
        _ = -γ₂ := by simp)

/-- The fundamental domain `ModularGroup.fd` is invariant under the reflection `UpperHalfPlane.J`
(`x ↦ -x`). -/
theorem reflection_J_mem_fd_iff (τ : ℍ) :
    UpperHalfPlane.J • τ ∈ ModularGroup.fd ↔ τ ∈ ModularGroup.fd := by
  have hnorm : Complex.normSq ((UpperHalfPlane.J • τ : ℍ) : ℂ) = Complex.normSq (τ : ℂ) := by
    simp [Complex.normSq_apply, UpperHalfPlane.J_smul_re, UpperHalfPlane.J_smul_im]
  simp only [mem_fundamentalDomain_normSq_iff, hnorm, UpperHalfPlane.J_smul_re, abs_neg]

end FundamentalDomain

section Generators

/-- Parabolic translation generator `U = !![1, 1; 0, 1]` (`ModularGroup.T`) in `SL(2, ℤ)`. -/
def modU : SL(2, ℤ) := ModularGroup.T

/-- Elliptic inversion generator `V = !![0, -1; 1, 0]` (`ModularGroup.S`) in `SL(2, ℤ)`. -/
def modV : SL(2, ℤ) := ModularGroup.S

/-- Order-six elliptic generator `P = V * U = !![0, -1; 1, 1]` in `SL(2, ℤ)`. -/
def modP : SL(2, ℤ) := modV * modU

/-- Explicit definition of `modU`. -/
theorem modU_def : modU = ModularGroup.T := by rfl

/-- Explicit definition of `modV`. -/
theorem modV_def : modV = ModularGroup.S := by rfl

/-- Explicit definition of `modP`. -/
theorem modP_def : modP = modV * modU := by rfl

/-- Compatibility of `modP` with the canonical TauCeti generator `TauCeti.ModularGroup.R`. -/
theorem modP_eq_R : modP = TauCeti.ModularGroup.R := by
  rw [modP_def, modV_def, modU_def, TauCeti.ModularGroup.R_def]

/-- Explicit matrix entries of `modU`. -/
@[simp]
theorem modU_coe : (modU : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
  rw [modU_def, ModularGroup.coe_T]

/-- Explicit matrix entries of `modV`. -/
@[simp]
theorem modV_coe : (modV : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 0] := by
  rw [modV_def, ModularGroup.coe_S]

/-- Explicit matrix entries of `modP`. -/
@[simp]
theorem modP_coe : (modP : Matrix (Fin 2) (Fin 2) ℤ) = !![0, -1; 1, 1] := by
  rw [modP_eq_R, TauCeti.ModularGroup.coe_R]

/-- Explicit matrix entries of `modP ^ 2`. -/
theorem modP_sq_coe : (modP ^ 2 : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
  rw [modP_coe]
  decide

/-- Explicit matrix entries of `(modP ^ 2 : SL(2, ℤ))`. -/
theorem coe_modP_sq : ((modP ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![-1, -1; 1, 0] := by
  rw [Matrix.SpecialLinearGroup.coe_pow, modP_sq_coe]

/-- The square of `modV` is `-1` in `SL(2, ℤ)`. -/
@[simp]
theorem modV_sq : modV ^ 2 = (-1 : SL(2, ℤ)) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_pow, modV_coe]
  decide

/-- `modV ^ 4 = 1` in `SL(2, ℤ)`. -/
@[simp]
theorem modV_pow_four : modV ^ 4 = (1 : SL(2, ℤ)) := by
  calc
    modV ^ 4 = (modV ^ 2) ^ 2 := by rw [← pow_mul]
    _ = (-1 : SL(2, ℤ)) ^ 2 := by rw [modV_sq]
    _ = 1 := by simp

/-- The inverse of `modV` is `-modV` in `SL(2, ℤ)`. -/
theorem modV_inv : modV⁻¹ = -modV := by
  rw [modV_def, ModularGroup.S_inv]

/-- `modP ^ 3 = -1` in `SL(2, ℤ)`. -/
@[simp]
theorem modP_pow_three : modP ^ 3 = (-1 : SL(2, ℤ)) := by
  rw [modP_eq_R, TauCeti.ModularGroup.R_pow_three]

/-- `modP ^ 6 = 1` in `SL(2, ℤ)`. -/
@[simp]
theorem modP_pow_six : modP ^ 6 = (1 : SL(2, ℤ)) := by
  rw [modP_eq_R, TauCeti.ModularGroup.R_pow_six]

/-- Projective relation `(modV : PSL(2, ℤ)) ^ 2 = 1`. -/
theorem coe_modV_sq : (modV : PSL(2, ℤ)) ^ 2 = 1 := by
  rw [modV_def, TauCeti.ModularGroup.coe_S_sq]

/-- Projective relation `(modV : PSL(2, ℤ))⁻¹ = modV`. -/
theorem coe_modV_inv : (modV : PSL(2, ℤ))⁻¹ = modV := by
  rw [modV_def, TauCeti.ModularGroup.coe_S_inv]

/-- Projective relation `(modP : PSL(2, ℤ)) ^ 3 = 1`. -/
theorem coe_modP_pow_three : (modP : PSL(2, ℤ)) ^ 3 = 1 := by
  rw [modP_eq_R, TauCeti.ModularGroup.coe_R_pow_three]

/-- Möbius action of `modU` on the upper half-plane: `modU • τ = τ + 1`. -/
theorem modU_smul (τ : ℍ) : ((modU • τ : ℍ) : ℂ) = τ + 1 := by
  rw [modU_def, ModularGroup.coe_T_smul]

/-- Integer-power Möbius action of `modU` on the upper half-plane: `modU ^ n • τ = τ + n`. -/
theorem modU_zpow_smul (n : ℤ) (τ : ℍ) : ((modU ^ n • τ : ℍ) : ℂ) = τ + n := by
  rw [modU_def, ModularGroup.coe_T_zpow_smul_eq]

/-- Möbius action of `modV` on the upper half-plane: `modV • τ = -1 / τ`. -/
theorem modV_smul (τ : ℍ) : ((modV • τ : ℍ) : ℂ) = -1 / τ := by
  rw [modV_def, ModularGroup.coe_S_smul]

/-- Möbius action of `modP` on the upper half-plane: `modP • τ = -1 / (τ + 1)`. -/
theorem modP_smul (τ : ℍ) : ((modP • τ : ℍ) : ℂ) = -1 / (τ + 1) := by
  rw [modP_def, mul_smul, modV_smul, modU_smul]

/-- Möbius action of `modP ^ 2` on the upper half-plane: `modP ^ 2 • τ = -(τ + 1) / τ`. -/
theorem modP_sq_smul (τ : ℍ) : ((modP ^ 2 • τ : ℍ) : ℂ) = -(τ + 1) / τ := by
  rw [pow_two, mul_smul, modP_smul, modP_smul]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  have hτ1 : (τ : ℂ) + 1 ≠ 0 := by
    intro h
    have him : ((τ : ℂ) + 1).im = (0 : ℂ).im := congrArg Complex.im h
    simp only [Complex.add_im, coe_im, Complex.one_im, add_zero, Complex.zero_im] at him
    exact τ.im_ne_zero him
  field_simp [hτ, hτ1]
  ring

end Generators

section RankinRepresentation

/-- Predicate characterizing valid Rankin index tuples `[p₀, ..., pₙ]` (`p ≠ []`, all entries
`≤ 2`, and all strictly interior entries `0 < p[i]` for `0 < i` and `i + 1 < p.length`). -/
def IsRankinTuple (p : List ℕ) : Prop :=
  p ≠ [] ∧ (∀ x ∈ p, x ≤ 2) ∧
    ∀ (i : ℕ) (hi : i < p.length), 0 < i → i + 1 < p.length → 0 < p[i]

/-- Explicit definition of `IsRankinTuple`. -/
theorem isRankinTuple_def (p : List ℕ) :
    IsRankinTuple p ↔
      p ≠ [] ∧ (∀ x ∈ p, x ≤ 2) ∧
        ∀ (i : ℕ) (hi : i < p.length), 0 < i → i + 1 < p.length → 0 < p[i] := by
  rfl

/-- The empty list is not a valid Rankin tuple. -/
@[simp]
theorem isRankinTuple_nil : ¬ IsRankinTuple [] := by
  rintro ⟨h, _⟩
  exact h rfl

/-- Singleton characterization of `IsRankinTuple`. -/
@[simp]
theorem isRankinTuple_singleton {a : ℕ} : IsRankinTuple [a] ↔ a ≤ 2 := by
  rw [isRankinTuple_def]
  constructor
  · rintro ⟨_, hle, _⟩
    exact hle a List.mem_cons_self
  · intro ha
    refine ⟨List.cons_ne_nil a [], fun x hx ↦ ?_, fun i hi h0 h1 ↦ ?_⟩
    · simp only [List.mem_singleton] at hx
      exact hx ▸ ha
    · simp only [List.length_singleton] at h1
      omega

/-- Pair characterization of `IsRankinTuple`. -/
@[simp]
theorem isRankinTuple_pair {a b : ℕ} : IsRankinTuple [a, b] ↔ a ≤ 2 ∧ b ≤ 2 := by
  rw [isRankinTuple_def]
  constructor
  · rintro ⟨_, hle, _⟩
    exact ⟨hle a (by simp), hle b (by simp)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨List.cons_ne_nil a [b], fun x hx ↦ ?_, fun i hi h0 h1 ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · rw [List.mem_singleton] at hx'
        exact hx' ▸ hb
    · simp only [List.length_cons, List.length_nil] at h1
      omega

/-- Recursive step characterization of `IsRankinTuple` for lists of length at least two. -/
theorem isRankinTuple_cons_cons {a b : ℕ} {t : List ℕ} :
    IsRankinTuple (a :: b :: t) ↔ a ≤ 2 ∧ IsRankinTuple (b :: t) ∧ (t ≠ [] → 0 < b) := by
  rw [isRankinTuple_def, isRankinTuple_def]
  constructor
  · rintro ⟨_, hle, hmid⟩
    refine ⟨hle a List.mem_cons_self, ⟨List.cons_ne_nil b t, fun x hx ↦ ?_, fun i hi h0 h1 ↦ ?_⟩,
      fun ht ↦ ?_⟩
    · exact hle x (List.mem_cons_of_mem a hx)
    · have hi' : i + 1 < (a :: b :: t).length := Nat.succ_lt_succ hi
      have h1' : (i + 1) + 1 < (a :: b :: t).length := Nat.succ_lt_succ h1
      simpa only [List.getElem_cons_succ] using hmid (i + 1) hi' (Nat.succ_pos i) h1'
    · have hlen : 1 + 1 < (a :: b :: t).length := by
        simp only [List.length_cons]
        have := List.length_pos_of_ne_nil ht
        omega
      have := hmid 1 (by simp) Nat.zero_lt_one hlen
      simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using this
  · rintro ⟨ha, ⟨_, hle, hmid⟩, hb⟩
    refine ⟨List.cons_ne_nil a (b :: t), fun x hx ↦ ?_, fun i hi h0 h1 ↦ ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hle x hx'
    · cases i with
      | zero => exact absurd h0 (Nat.lt_irrefl 0)
      | succ j =>
        cases j with
        | zero =>
          have ht : t ≠ [] := by
            intro hnil
            subst hnil
            simp only [List.length_cons, List.length_nil] at h1
            omega
          simpa only [List.getElem_cons_succ, List.getElem_cons_zero] using hb ht
        | succ k =>
          have hi' : k + 1 < (b :: t).length := by
            simp only [List.length_cons] at hi ⊢; omega
          have h1' : (k + 1) + 1 < (b :: t).length := by
            simp only [List.length_cons] at h1 ⊢; omega
          simpa only [List.getElem_cons_succ] using hmid (k + 1) hi' (Nat.succ_pos k) h1'

/-- Rankin's word evaluation `T[r, p₀, ..., pₙ] = (-1)^r P^(2p₀) V P^(2p₁) V ... V P^(2pₙ)` in
`SL(2, ℤ)`, where `r : Bool` encodes the central sign `(-1)^r` and `p = [p₀, ..., pₙ]`. -/
def rankinWord (r : Bool) (p : List ℕ) : SL(2, ℤ) :=
  match p with
  | [] => 1
  | p₀ :: ps =>
    (if r then (-1 : SL(2, ℤ)) else 1) * modP ^ (2 * p₀) *
      (ps.map fun k ↦ modV * modP ^ (2 * k)).prod

/-- Explicit definition of `rankinWord`. -/
theorem rankinWord_def (r : Bool) (p : List ℕ) :
    rankinWord r p =
      match p with
      | [] => 1
      | p₀ :: ps =>
        (if r then (-1 : SL(2, ℤ)) else 1) * modP ^ (2 * p₀) *
          (ps.map fun k ↦ modV * modP ^ (2 * k)).prod := by
  rfl

/-- Evaluation of `rankinWord` on the empty list. -/
@[simp]
theorem rankinWord_nil (r : Bool) : rankinWord r [] = 1 := by
  rfl

/-- Evaluation of `rankinWord` on a nonempty list `p₀ :: ps`. -/
@[simp]
theorem rankinWord_cons (r : Bool) (p₀ : ℕ) (ps : List ℕ) :
    rankinWord r (p₀ :: ps) =
      (if r then (-1 : SL(2, ℤ)) else 1) * modP ^ (2 * p₀) *
        (ps.map fun k ↦ modV * modP ^ (2 * k)).prod := by
  rfl

/-- Evaluation of `rankinWord` on a singleton `[p₀]`. -/
theorem rankinWord_singleton (r : Bool) (p₀ : ℕ) :
    rankinWord r [p₀] = (if r then (-1 : SL(2, ℤ)) else 1) * modP ^ (2 * p₀) := by
  simp [rankinWord_cons]

/-- Recursive factorization of `rankinWord` on lists of length at least two. -/
theorem rankinWord_cons_cons (r : Bool) (p₀ p₁ : ℕ) (ps : List ℕ) :
    rankinWord r (p₀ :: p₁ :: ps) = rankinWord r [p₀] * modV * rankinWord false (p₁ :: ps) := by
  rw [rankinWord_cons, rankinWord_singleton, rankinWord_cons]
  simp [mul_assoc]

/-- Negating the sign bit `r` negates `rankinWord` for nonempty lists. -/
theorem rankinWord_true_eq_neg {p : List ℕ} (hp : p ≠ []) :
    rankinWord true p = -rankinWord false p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons p₀ ps =>
    simp [rankinWord_cons]

/-- The central sign bit `r` acts trivially on `ℍ`. -/
theorem rankinWord_smul_eq_false (r : Bool) (p : List ℕ) (τ : ℍ) :
    rankinWord r p • τ = rankinWord false p • τ := by
  cases r with
  | false => rfl
  | true =>
    cases p with
    | nil => rfl
    | cons p₀ ps =>
      rw [rankinWord_true_eq_neg (List.cons_ne_nil p₀ ps), ModularGroup.SL_neg_smul]

/-- Explicit iterated Möbius action of `rankinWord r (p₀ :: ps)` on `τ : ℍ`. -/
theorem rankinWord_smul_eq (r : Bool) (p₀ : ℕ) (ps : List ℕ) (τ : ℍ) :
    rankinWord r (p₀ :: ps) • τ =
      (modP ^ (2 * p₀)) • (ps.foldr (fun k z ↦ modV • (modP ^ (2 * k)) • z) τ) := by
  rw [rankinWord_smul_eq_false, rankinWord_cons]
  simp only [Bool.false_eq_true, ite_false, one_mul, mul_smul]
  congr 1
  induction ps with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, mul_smul, ih]

private abbrev RankinFactorFamily : Bool → Type :=
  fun b ↦ Bool.rec (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) b

section RankinFreeProduct

private local instance instDecidableEqRankinFactorFamily :
    ∀ b : Bool, DecidableEq (RankinFactorFamily b)
  | false => inferInstanceAs (DecidableEq (Multiplicative (ZMod 2)))
  | true => inferInstanceAs (DecidableEq (Multiplicative (ZMod 3)))

private def mulZMod3NegEquiv : Multiplicative (ZMod 3) ≃* Multiplicative (ZMod 3) where
  toFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (-Multiplicative.toAdd x)
  left_inv x := by simp
  right_inv x := by simp
  map_mul' x y := by simp [mul_comm]

private noncomputable def rankinCoprodEquiv :
    Monoid.Coprod (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)) ≃* PSL(2, ℤ) :=
  ((MulEquiv.coprodCongr (MulEquiv.refl _) mulZMod3NegEquiv).trans
    ModularGroup.psl2zCoprodEquiv).trans (MulAut.conj (modV : PSL(2, ℤ)))

private noncomputable def rankinWordEquivPSL :
    Monoid.CoprodI.Word RankinFactorFamily ≃ PSL(2, ℤ) :=
  Monoid.CoprodI.Word.equiv.symm.trans
    ((Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).toEquiv.trans
      rankinCoprodEquiv.toEquiv)

private def evalLetterPSL (l : Σ b : Bool, RankinFactorFamily b) : PSL(2, ℤ) :=
  match l with
  | ⟨false, x⟩ => ((modV ^ (Multiplicative.toAdd x).val : SL(2, ℤ)) : PSL(2, ℤ))
  | ⟨true, y⟩ => ((modP ^ (2 * (Multiplicative.toAdd y).val) : SL(2, ℤ)) : PSL(2, ℤ))

private lemma rankinCoprodEquiv_inl_of_coprodBool (x : Multiplicative (ZMod 2)) :
    rankinCoprodEquiv
        (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
          (Monoid.CoprodI.of (M := RankinFactorFamily) (i := false) x)) =
      ((modV ^ (Multiplicative.toAdd x).val : SL(2, ℤ)) : PSL(2, ℤ)) := by
  have hx_lt : (Multiplicative.toAdd x).val < 2 := ZMod.val_lt _
  have hx_eq : x = Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 2) := by
    rw [ZMod.natCast_zmod_val]
    exact (Equiv.apply_symm_apply _ x).symm
  interval_cases hval : (Multiplicative.toAdd x).val
  · have hx1 : x = 1 := by simpa using hx_eq
    subst hx1
    simp
  · have hx1 : x = Multiplicative.ofAdd (1 : ZMod 2) := by simpa using hx_eq
    rw [hx1, pow_one]
    change rankinCoprodEquiv
      (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
        (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec (Multiplicative (ZMod 2))
          (Multiplicative (ZMod 3)) b) (i := false) (Multiplicative.ofAdd (1 : ZMod 2)))) =
      (modV : PSL(2, ℤ))
    rw [Monoid.coprodBoolEquiv_apply_of_false]
    simp only [rankinCoprodEquiv, MulEquiv.trans_apply, MulEquiv.coprodCongr_apply,
      Monoid.Coprod.map_apply_inl, ModularGroup.psl2zCoprodEquiv_apply,
      ModularGroup.psl2zCoprodHom_inl, MulAut.conj_apply]
    have hv : (Multiplicative.toAdd
        ((MulEquiv.refl (Multiplicative (ZMod 2))).toMonoidHom
          (Multiplicative.ofAdd (1 : ZMod 2)))).val = 1 := rfl
    change (modV : PSL(2, ℤ)) * (ModularGroup.S : PSL(2, ℤ)) ^ (Multiplicative.toAdd
        ((MulEquiv.refl (Multiplicative (ZMod 2))).toMonoidHom
          (Multiplicative.ofAdd (1 : ZMod 2)))).val * (modV : PSL(2, ℤ))⁻¹ =
      (modV : PSL(2, ℤ))
    rw [hv, pow_one, modV_def]
    group

private lemma coe_modV_mul_TS_mul_modV_inv :
    (modV : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) *
        (modV : PSL(2, ℤ))⁻¹ =
      (modP : PSL(2, ℤ)) := by
  rw [modP_def, modV_def, modU_def]
  simp only [QuotientGroup.mk_mul]
  group

private lemma rankinCoprodEquiv_inr_of_coprodBool (y : Multiplicative (ZMod 3)) :
    rankinCoprodEquiv
        (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
          (Monoid.CoprodI.of (M := RankinFactorFamily) (i := true) y)) =
      ((modP ^ (2 * (Multiplicative.toAdd y).val) : SL(2, ℤ)) : PSL(2, ℤ)) := by
  have hy_lt : (Multiplicative.toAdd y).val < 3 := ZMod.val_lt _
  have hy_eq : y = Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod 3) := by
    rw [ZMod.natCast_zmod_val]
    exact (Equiv.apply_symm_apply _ y).symm
  interval_cases hval : (Multiplicative.toAdd y).val
  · have hy1 : y = 1 := by simpa using hy_eq
    subst hy1
    simp
  · have hy1 : y = Multiplicative.ofAdd (1 : ZMod 3) := by simpa using hy_eq
    rw [hy1, mul_one]
    change rankinCoprodEquiv
      (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
        (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec (Multiplicative (ZMod 2))
          (Multiplicative (ZMod 3)) b) (i := true) (Multiplicative.ofAdd (1 : ZMod 3)))) =
      ((modP ^ 2 : SL(2, ℤ)) : PSL(2, ℤ))
    rw [Monoid.coprodBoolEquiv_apply_of_true]
    simp only [rankinCoprodEquiv, MulEquiv.trans_apply, MulEquiv.coprodCongr_apply,
      Monoid.Coprod.map_apply_inr, ModularGroup.psl2zCoprodEquiv_apply,
      ModularGroup.psl2zCoprodHom_inr, MulAut.conj_apply]
    have hv : (Multiplicative.toAdd
        (mulZMod3NegEquiv.toMonoidHom (Multiplicative.ofAdd (1 : ZMod 3)))).val = 2 := rfl
    change (modV : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) ^
        (Multiplicative.toAdd
          (mulZMod3NegEquiv.toMonoidHom (Multiplicative.ofAdd (1 : ZMod 3)))).val *
        (modV : PSL(2, ℤ))⁻¹ = ((modP ^ 2 : SL(2, ℤ)) : PSL(2, ℤ))
    rw [hv]
    calc
      (modV : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) ^ 2 *
          (modV : PSL(2, ℤ))⁻¹
          = ((modV : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) *
              (modV : PSL(2, ℤ))⁻¹) ^ 2 := by rw [pow_two, pow_two]; group
      _ = ((modP ^ 2 : SL(2, ℤ)) : PSL(2, ℤ)) := by
            rw [coe_modV_mul_TS_mul_modV_inv, QuotientGroup.mk_pow]
  · have hy2 : y = Multiplicative.ofAdd (2 : ZMod 3) := by simpa using hy_eq
    rw [hy2]
    change rankinCoprodEquiv
      (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))
        (Monoid.CoprodI.of (M := fun b : Bool ↦ Bool.rec (Multiplicative (ZMod 2))
          (Multiplicative (ZMod 3)) b) (i := true) (Multiplicative.ofAdd (2 : ZMod 3)))) =
      ((modP ^ (2 * 2) : SL(2, ℤ)) : PSL(2, ℤ))
    rw [Monoid.coprodBoolEquiv_apply_of_true]
    simp only [rankinCoprodEquiv, MulEquiv.trans_apply, MulEquiv.coprodCongr_apply,
      Monoid.Coprod.map_apply_inr, ModularGroup.psl2zCoprodEquiv_apply,
      ModularGroup.psl2zCoprodHom_inr, MulAut.conj_apply]
    have hv : (Multiplicative.toAdd
        (mulZMod3NegEquiv.toMonoidHom (Multiplicative.ofAdd (2 : ZMod 3)))).val = 1 := rfl
    change (modV : PSL(2, ℤ)) * ((ModularGroup.T : PSL(2, ℤ)) * ModularGroup.S) ^
        (Multiplicative.toAdd
          (mulZMod3NegEquiv.toMonoidHom (Multiplicative.ofAdd (2 : ZMod 3)))).val *
        (modV : PSL(2, ℤ))⁻¹ = ((modP ^ (2 * 2) : SL(2, ℤ)) : PSL(2, ℤ))
    rw [hv, pow_one, coe_modV_mul_TS_mul_modV_inv, show 2 * 2 = 3 + 1 from rfl, pow_add,
      QuotientGroup.mk_mul, QuotientGroup.mk_pow, coe_modP_pow_three, one_mul, pow_one]

private lemma rankinWordEquivPSL_apply (w : Monoid.CoprodI.Word RankinFactorFamily) :
    rankinWordEquivPSL w = (w.toList.map evalLetterPSL).prod := by
  let ψ : Monoid.CoprodI RankinFactorFamily →* PSL(2, ℤ) :=
    rankinCoprodEquiv.toMonoidHom.comp
      (Monoid.coprodBoolEquiv (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))).toMonoidHom
  change ψ (Monoid.CoprodI.Word.equiv.symm w) = (w.toList.map evalLetterPSL).prod
  have hsymm : Monoid.CoprodI.Word.equiv.symm w = w.prod := rfl
  rw [hsymm, Monoid.CoprodI.Word.prod, map_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ ↦ ?_
  rcases l with ⟨b, x⟩
  cases b
  · exact rankinCoprodEquiv_inl_of_coprodBool x
  · exact rankinCoprodEquiv_inr_of_coprodBool x

private def letterTrue (k : ℕ) : List (Σ b : Bool, RankinFactorFamily b) :=
  if k = 0 then [] else [⟨true, Multiplicative.ofAdd (k : ZMod 3)⟩]

private def rankinList : List ℕ → List (Σ b : Bool, RankinFactorFamily b)
  | [] => []
  | p₀ :: ps =>
    letterTrue p₀ ++ ps.flatMap (fun k ↦ [⟨false, Multiplicative.ofAdd 1⟩] ++ letterTrue k)

private def tailToRankin : List (Σ b : Bool, RankinFactorFamily b) → List ℕ
  | [] => []
  | ⟨false, _⟩ :: [] => [0]
  | ⟨false, _⟩ :: ⟨true, y⟩ :: rest => (Multiplicative.toAdd y).val :: tailToRankin rest
  | _ => []

private def wordListToRankin : List (Σ b : Bool, RankinFactorFamily b) → List ℕ
  | [] => [0]
  | ⟨true, y⟩ :: rest => (Multiplicative.toAdd y).val :: tailToRankin rest
  | ⟨false, x⟩ :: rest => 0 :: tailToRankin (⟨false, x⟩ :: rest)

private lemma letterTrue_prod_eval {k : ℕ} (hk : k ≤ 2) :
    ((letterTrue k).map evalLetterPSL).prod =
      ((modP ^ (2 * k) : SL(2, ℤ)) : PSL(2, ℤ)) := by
  interval_cases k
  · simp [letterTrue]
  · simp [letterTrue, evalLetterPSL, show (1 : ZMod 3).val = 1 from rfl]
  · simp [letterTrue, evalLetterPSL, show (2 : ZMod 3).val = 2 from rfl]

private lemma flatMap_prod_eval (ps : List ℕ) (hps : ∀ k ∈ ps, k ≤ 2) :
    ((ps.flatMap (fun k ↦ [⟨false, Multiplicative.ofAdd 1⟩] ++ letterTrue k)).map
        evalLetterPSL).prod =
      ((ps.map fun k ↦ modV * modP ^ (2 * k)).prod : PSL(2, ℤ)) := by
  induction ps with
  | nil => simp
  | cons k ks ih =>
    have hk : k ≤ 2 := hps k List.mem_cons_self
    have hks : ∀ x ∈ ks, x ≤ 2 := fun x hx ↦ hps x (List.mem_cons_of_mem k hx)
    have hV : evalLetterPSL ⟨false, Multiplicative.ofAdd 1⟩ = (modV : PSL(2, ℤ)) := by
      simp [evalLetterPSL, show (1 : ZMod 2).val = 1 from rfl]
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one, ih hks, hV,
      letterTrue_prod_eval hk, QuotientGroup.mk_mul]

private lemma rankinList_prod_eval {p : List ℕ} (hp : IsRankinTuple p) :
    ((rankinList p).map evalLetterPSL).prod = ((rankinWord false p : SL(2, ℤ)) : PSL(2, ℤ)) := by
  cases p with
  | nil => exact absurd hp isRankinTuple_nil
  | cons p₀ ps =>
    have hp₀ : p₀ ≤ 2 := hp.2.1 p₀ List.mem_cons_self
    have hps : ∀ k ∈ ps, k ≤ 2 := fun k hk ↦ hp.2.1 k (List.mem_cons_of_mem p₀ hk)
    simp only [rankinList, rankinWord_cons, Bool.false_eq_true, ite_false, one_mul,
      List.map_append, List.prod_append, QuotientGroup.mk_mul, letterTrue_prod_eval hp₀,
      flatMap_prod_eval ps hps]

private lemma rankinList_ne_one {p : List ℕ} (hp : IsRankinTuple p) :
    ∀ l ∈ rankinList p, l.2 ≠ 1 := by
  cases p with
  | nil => exact absurd hp isRankinTuple_nil
  | cons p₀ ps =>
    have hp₀ : p₀ ≤ 2 := hp.2.1 p₀ List.mem_cons_self
    have hps : ∀ k ∈ ps, k ≤ 2 := fun k hk ↦ hp.2.1 k (List.mem_cons_of_mem p₀ hk)
    have hlt : ∀ x ≤ 2, ∀ l ∈ letterTrue x, l.2 ≠ 1 := by
      intro x hx l hl
      interval_cases x <;> simp only [letterTrue, List.not_mem_nil, List.mem_singleton,
        ite_true, ite_false, show (1 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 0 by decide] at hl
      · rcases hl with rfl; decide
      · rcases hl with rfl; decide
    intro l hl
    simp only [rankinList, List.mem_append, List.mem_flatMap] at hl
    rcases hl with hl | ⟨k, hkmem, hlk⟩
    · exact hlt p₀ hp₀ l hl
    · simp only [List.mem_singleton] at hlk
      rcases hlk with rfl | hmem
      · decide
      · exact hlt k (hps k hkmem) l hmem

private lemma flatMap_rankin_chain_ne (ps : List ℕ)
    (hps_mid : ∀ (i : ℕ) (hi : i < ps.length), i + 1 < ps.length → 0 < ps[i]) :
    (ps.flatMap (fun k ↦ [⟨false, Multiplicative.ofAdd 1⟩] ++ letterTrue k)).IsChain
      (fun a b ↦ a.1 ≠ b.1) := by
  induction ps with
  | nil => simp
  | cons k ks ih =>
    cases ks with
    | nil =>
      by_cases hk0 : k = 0 <;> simp [hk0, letterTrue]
    | cons k' ks' =>
      have hk_pos : 0 < k := hps_mid 0 (by simp) (by simp)
      have hk0 : k ≠ 0 := hk_pos.ne'
      have hks_mid : ∀ (i : ℕ) (hi : i < (k' :: ks').length),
          i + 1 < (k' :: ks').length → 0 < (k' :: ks')[i] := by
        intro i hi h1
        exact hps_mid (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ h1)
      have hih := ih hks_mid
      have hlt : letterTrue k = [⟨true, Multiplicative.ofAdd (k : ZMod 3)⟩] := by
        simp [letterTrue, hk0]
      rw [List.flatMap_cons, hlt, List.singleton_append, List.cons_append, List.singleton_append]
      refine List.IsChain.cons (List.IsChain.cons hih fun b hb ↦ ?_) fun b hb ↦ ?_
      · simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hb
        subst hb
        dsimp only
        decide
      · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
        subst hb
        dsimp only
        decide

private lemma rankinList_chain_ne {p : List ℕ} (hp : IsRankinTuple p) :
    (rankinList p).IsChain (fun a b ↦ a.1 ≠ b.1) := by
  cases p with
  | nil => exact absurd hp isRankinTuple_nil
  | cons p₀ ps =>
    have hps_mid : ∀ (i : ℕ) (hi : i < ps.length), i + 1 < ps.length → 0 < ps[i] := by
      intro i hi h1
      exact hp.2.2 (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_pos i) (Nat.succ_lt_succ h1)
    have htail := flatMap_rankin_chain_ne ps hps_mid
    by_cases hp₀ : p₀ = 0
    · simpa [rankinList, letterTrue, hp₀] using htail
    · have hlt : letterTrue p₀ = [⟨true, Multiplicative.ofAdd (p₀ : ZMod 3)⟩] := by
        simp [letterTrue, hp₀]
      rw [rankinList, hlt, List.singleton_append]
      refine List.IsChain.cons htail fun b hb ↦ ?_
      cases ps with
      | nil => simp at hb
      | cons k ks =>
        simp only [List.flatMap_cons, List.cons_append, List.head?_cons, Option.mem_def,
          Option.some.injEq] at hb
        subst hb
        dsimp only
        decide

private noncomputable def rankinToWord {p : List ℕ} (hp : IsRankinTuple p) :
    Monoid.CoprodI.Word RankinFactorFamily where
  toList := rankinList p
  ne_one := rankinList_ne_one hp
  chain_ne := rankinList_chain_ne hp

private lemma tailToRankin_flatMap (ps : List ℕ)
    (hps_le : ∀ x ∈ ps, x ≤ 2)
    (hps_mid : ∀ (i : ℕ) (hi : i < ps.length), i + 1 < ps.length → 0 < ps[i]) :
    tailToRankin (ps.flatMap (fun k ↦ [⟨false, Multiplicative.ofAdd 1⟩] ++ letterTrue k)) = ps := by
  induction ps with
  | nil => simp [tailToRankin]
  | cons k ks ih =>
    have hk_le : k ≤ 2 := hps_le k List.mem_cons_self
    have hks_le : ∀ x ∈ ks, x ≤ 2 := fun x hx ↦ hps_le x (List.mem_cons_of_mem k hx)
    cases ks with
    | nil =>
      interval_cases k
      · simp [letterTrue, tailToRankin]
      · simp [letterTrue, tailToRankin, show (1 : ZMod 3).val = 1 from rfl]
      · simp [letterTrue, tailToRankin, show (2 : ZMod 3).val = 2 from rfl]
    | cons k' ks' =>
      have hk_pos : 0 < k := hps_mid 0 (by simp) (by simp)
      have hk0 : k ≠ 0 := hk_pos.ne'
      have hks_mid : ∀ (i : ℕ) (hi : i < (k' :: ks').length),
          i + 1 < (k' :: ks').length → 0 < (k' :: ks')[i] := by
        intro i hi h1
        exact hps_mid (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ h1)
      have hih := ih hks_le hks_mid
      have hlt : letterTrue k = [⟨true, Multiplicative.ofAdd (k : ZMod 3)⟩] := by
        simp [letterTrue, hk0]
      rw [List.flatMap_cons, hlt, List.singleton_append, List.cons_append, List.singleton_append]
      have hk_val : (Multiplicative.toAdd (Multiplicative.ofAdd (k : ZMod 3))).val = k := by
        interval_cases k <;> rfl
      change (Multiplicative.toAdd (Multiplicative.ofAdd (k : ZMod 3))).val ::
          tailToRankin ((k' :: ks').flatMap
            fun k ↦ [⟨false, Multiplicative.ofAdd 1⟩] ++ letterTrue k) = k :: k' :: ks'
      rw [hih, hk_val]

private lemma wordListToRankin_rankinList {p : List ℕ} (hp : IsRankinTuple p) :
    wordListToRankin (rankinList p) = p := by
  cases p with
  | nil => exact absurd hp isRankinTuple_nil
  | cons p₀ ps =>
    have hp₀ : p₀ ≤ 2 := hp.2.1 p₀ List.mem_cons_self
    have hps_le : ∀ x ∈ ps, x ≤ 2 := fun x hx ↦ hp.2.1 x (List.mem_cons_of_mem p₀ hx)
    have hps_mid : ∀ (i : ℕ) (hi : i < ps.length), i + 1 < ps.length → 0 < ps[i] := by
      intro i hi h1
      exact hp.2.2 (i + 1) (Nat.succ_lt_succ hi) (Nat.succ_pos i) (Nat.succ_lt_succ h1)
    have htail := tailToRankin_flatMap ps hps_le hps_mid
    by_cases hp₀0 : p₀ = 0
    · subst hp₀0
      cases ps with
      | nil => simp [rankinList, letterTrue, wordListToRankin]
      | cons k ks =>
        rw [rankinList, show letterTrue 0 = [] by simp [letterTrue], List.nil_append,
          List.flatMap_cons, List.singleton_append, List.cons_append]
        exact congrArg (List.cons 0) htail
    · have hp₀_val : (Multiplicative.toAdd (Multiplicative.ofAdd (p₀ : ZMod 3))).val = p₀ := by
        interval_cases p₀ <;> first | exact absurd rfl hp₀0 | rfl
      have hlt : letterTrue p₀ = [⟨true, Multiplicative.ofAdd (p₀ : ZMod 3)⟩] := by
        simp [letterTrue, hp₀0]
      rw [rankinList, hlt, List.singleton_append, wordListToRankin, htail, hp₀_val]

private lemma zmod2_eq_ofAdd_one_of_ne_one {x : Multiplicative (ZMod 2)} (hx : x ≠ 1) :
    x = Multiplicative.ofAdd 1 := by
  have hx_lt : (Multiplicative.toAdd x).val < 2 := ZMod.val_lt _
  have hx_eq : x = Multiplicative.ofAdd ((Multiplicative.toAdd x).val : ZMod 2) := by
    rw [ZMod.natCast_zmod_val]
    exact (Equiv.apply_symm_apply _ x).symm
  interval_cases hval : (Multiplicative.toAdd x).val
  · exfalso
    apply hx
    simpa using hx_eq
  · simpa using hx_eq

private lemma zmod3_val_pos_and_le_two {y : Multiplicative (ZMod 3)} (hy : y ≠ 1) :
    0 < (Multiplicative.toAdd y).val ∧ (Multiplicative.toAdd y).val ≤ 2 := by
  have hy_lt : (Multiplicative.toAdd y).val < 3 := ZMod.val_lt _
  have hy_eq : y = Multiplicative.ofAdd ((Multiplicative.toAdd y).val : ZMod 3) := by
    rw [ZMod.natCast_zmod_val]
    exact (Equiv.apply_symm_apply _ y).symm
  have hne0 : (Multiplicative.toAdd y).val ≠ 0 := by
    intro h0
    apply hy
    rw [hy_eq, h0, Nat.cast_zero]
    rfl
  omega

private lemma tailToRankin_spec (n : ℕ) :
    ∀ (l : List (Σ b : Bool, RankinFactorFamily b)),
      l.length ≤ n →
      (∀ z ∈ l, z.2 ≠ 1) →
      l.IsChain (fun a b ↦ a.1 ≠ b.1) →
      (∀ z ∈ l.head?, z.1 = false) →
      (∀ x ∈ tailToRankin l, x ≤ 2) ∧
      (∀ (i : ℕ) (hi : i < (tailToRankin l).length), i + 1 < (tailToRankin l).length →
        0 < (tailToRankin l)[i]) ∧
      (tailToRankin l).flatMap (fun k ↦ [⟨false, Multiplicative.ofAdd 1⟩] ++ letterTrue k) = l := by
  induction n with
  | zero =>
    intro l hlen _ _ _
    have hl : l = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hl
    simp [tailToRankin]
  | succ n ih =>
    intro l hlen hne hch hhead
    rcases l with _ | ⟨⟨b, x⟩, t⟩
    · simp [tailToRankin]
    · have hb : b = false := hhead ⟨b, x⟩ rfl
      subst hb
      have hx : x = Multiplicative.ofAdd 1 :=
        zmod2_eq_ofAdd_one_of_ne_one (hne ⟨false, x⟩ List.mem_cons_self)
      rcases t with _ | ⟨⟨b', y⟩, rest⟩
      · subst hx
        simp [tailToRankin, letterTrue]
      · have hb' : b' = true := by
          have hrel : (false : Bool) ≠ b' := (List.isChain_cons_cons.mp hch).1
          cases b' <;> [exact absurd rfl hrel; rfl]
        subst hb'
        have hy_ne : y ≠ 1 := hne ⟨true, y⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨hy_pos, hy_le⟩ := zmod3_val_pos_and_le_two hy_ne
        have hy_ne0 : (Multiplicative.toAdd y).val ≠ 0 := hy_pos.ne'
        have hch_t : (⟨true, y⟩ :: rest).IsChain (fun a b ↦ a.1 ≠ b.1) := hch.tail
        have hrest_head : ∀ z ∈ rest.head?, z.1 = false := by
          intro z hz
          have hrel := (List.isChain_cons.mp hch_t).1 z hz
          cases hz1 : z.1 <;> [rfl; exact absurd hz1 hrel.symm]
        have hrest_ne : ∀ z ∈ rest, z.2 ≠ 1 := fun z hz ↦
          hne z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))
        have hrest_len : rest.length ≤ n := by simp only [List.length_cons] at hlen; omega
        obtain ⟨ih_le, ih_mid, ih_flat⟩ :=
          ih rest hrest_len hrest_ne hch_t.tail hrest_head
        have hy_coe : (((Multiplicative.toAdd y).val : ℕ) : ZMod 3) = Multiplicative.toAdd y :=
          ZMod.natCast_zmod_val (Multiplicative.toAdd y)
        have hy_ofAdd : Multiplicative.ofAdd (((Multiplicative.toAdd y).val : ℕ) : ZMod 3) = y := by
          rw [hy_coe]
          exact Equiv.apply_symm_apply _ y
        have hlt : letterTrue (Multiplicative.toAdd y).val = [⟨true, y⟩] := by
          rw [letterTrue, ite_eq_right_iff.mpr (fun h ↦ absurd h hy_ne0), hy_ofAdd]
        refine ⟨?_, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hy_le
          · exact ih_le a ha'
        · intro i hi h1
          cases i with
          | zero => simpa [tailToRankin] using hy_pos
          | succ j =>
            have hj : j < (tailToRankin rest).length := by
              simpa [tailToRankin, List.length_cons] using Nat.pred_lt_pred (Nat.succ_ne_zero _) hi
            have hj1 : j + 1 < (tailToRankin rest).length := by
              simpa [tailToRankin, List.length_cons] using Nat.pred_lt_pred (Nat.succ_ne_zero _) h1
            simpa [tailToRankin] using ih_mid j hj hj1
        · rw [tailToRankin, List.flatMap_cons, hlt, List.singleton_append, List.cons_append,
            List.singleton_append, ih_flat, hx]

private lemma wordListToRankin_spec (w : Monoid.CoprodI.Word RankinFactorFamily) :
    IsRankinTuple (wordListToRankin w.toList) ∧
      rankinList (wordListToRankin w.toList) = w.toList := by
  rcases w with ⟨l, hne, hch⟩
  dsimp only
  cases l with
  | nil => simp [wordListToRankin, rankinList, letterTrue]
  | cons a rest =>
    rcases a with ⟨b, x⟩
    cases b
    · have hspec := tailToRankin_spec (⟨false, x⟩ :: rest).length (⟨false, x⟩ :: rest)
        (le_refl _) hne hch (fun z hz ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz; rfl)
      rcases hspec with ⟨hle, hmid, hflat⟩
      refine ⟨⟨List.cons_ne_nil 0 _, fun y hy ↦ ?_, fun i hi h0 h1 ↦ ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hle y hy'
      · cases i with
        | zero => exact absurd h0 (Nat.lt_irrefl 0)
        | succ j =>
          have hj : j < (tailToRankin (⟨false, x⟩ :: rest)).length := by
            simpa [wordListToRankin, List.length_cons] using
              Nat.pred_lt_pred (Nat.succ_ne_zero _) hi
          have hj1 : j + 1 < (tailToRankin (⟨false, x⟩ :: rest)).length := by
            simpa [wordListToRankin, List.length_cons] using
              Nat.pred_lt_pred (Nat.succ_ne_zero _) h1
          exact hmid j hj hj1
      · simpa [wordListToRankin, rankinList, letterTrue] using hflat
    · have hx_ne : x ≠ 1 := hne ⟨true, x⟩ List.mem_cons_self
      obtain ⟨hx_pos, hx_le⟩ := zmod3_val_pos_and_le_two hx_ne
      have hx_ne0 : (Multiplicative.toAdd x).val ≠ 0 := hx_pos.ne'
      have hrest_head : ∀ z ∈ rest.head?, z.1 = false := by
        intro z hz
        have hrel := (List.isChain_cons.mp hch).1 z hz
        cases hz1 : z.1 <;> [rfl; exact absurd hz1 hrel.symm]
      have hrest_ne : ∀ z ∈ rest, z.2 ≠ 1 := fun z hz ↦ hne z (List.mem_cons_of_mem _ hz)
      have hspec := tailToRankin_spec rest.length rest (le_refl _) hrest_ne hch.tail hrest_head
      rcases hspec with ⟨hle, hmid, hflat⟩
      have hx_coe : (((Multiplicative.toAdd x).val : ℕ) : ZMod 3) = Multiplicative.toAdd x :=
        ZMod.natCast_zmod_val (Multiplicative.toAdd x)
      have hx_ofAdd : Multiplicative.ofAdd (((Multiplicative.toAdd x).val : ℕ) : ZMod 3) = x := by
        rw [hx_coe]
        exact Equiv.apply_symm_apply _ x
      have hlt : letterTrue (Multiplicative.toAdd x).val = [⟨true, x⟩] := by
        rw [letterTrue, ite_eq_right_iff.mpr (fun h ↦ absurd h hx_ne0), hx_ofAdd]
      refine ⟨⟨List.cons_ne_nil _ _, fun y hy ↦ ?_, fun i hi h0 h1 ↦ ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx_le
        · exact hle y hy'
      · cases i with
        | zero => exact absurd h0 (Nat.lt_irrefl 0)
        | succ j =>
          have hj : j < (tailToRankin rest).length := by
            simpa [wordListToRankin, List.length_cons] using
              Nat.pred_lt_pred (Nat.succ_ne_zero _) hi
          have hj1 : j + 1 < (tailToRankin rest).length := by
            simpa [wordListToRankin, List.length_cons] using
              Nat.pred_lt_pred (Nat.succ_ne_zero _) h1
          exact hmid j hj hj1
      · rw [wordListToRankin, rankinList, hlt, List.singleton_append, hflat]

end RankinFreeProduct

private lemma sl2z_center_eq_one_or_neg_one {g : SL(2, ℤ)} (hg : g ∈ Subgroup.center SL(2, ℤ)) :
    g = 1 ∨ g = -1 := by
  have hT := Subgroup.mem_center_iff.mp hg ModularGroup.T
  have hS := Subgroup.mem_center_iff.mp hg ModularGroup.S
  have hT00 := congrArg (fun m : SL(2, ℤ) ↦ m 0 0) hT
  have hT01 := congrArg (fun m : SL(2, ℤ) ↦ m 0 1) hT
  have hS00 := congrArg (fun m : SL(2, ℤ) ↦ m 0 0) hS
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
    ModularGroup.coe_T, ModularGroup.coe_S, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one,
    mul_one, mul_zero, add_zero, one_mul, zero_add] at hT00 hT01 hS00
  have hc : g 1 0 = 0 := by omega
  have had : g 0 0 = g 1 1 := by omega
  have hb : g 0 1 = 0 := by omega
  have hdet := g.det_coe
  rw [Matrix.det_fin_two, hc, hb, had] at hdet
  have hsq : g 1 1 * g 1 1 = 1 := by omega
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hsq with h1 | h1
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [had, h1, hb, hc]
  · right; ext i j; fin_cases i <;> fin_cases j <;> simp [had, h1, hb, hc]

private lemma neg_one_mem_center_sl2z : (-1 : SL(2, ℤ)) ∈ Subgroup.center SL(2, ℤ) :=
  Subgroup.mem_center_iff.mpr fun g ↦ by simp

/-- Existence of Rankin's representation `T[r, p₀, ..., pₙ] = g` for every `g : SL(2, ℤ)`. -/
theorem exists_rankinWord (g : SL(2, ℤ)) :
    ∃ (r : Bool) (p : List ℕ), IsRankinTuple p ∧ rankinWord r p = g := by
  let w : Monoid.CoprodI.Word RankinFactorFamily := rankinWordEquivPSL.symm (g : PSL(2, ℤ))
  let p : List ℕ := wordListToRankin w.toList
  have hspec := wordListToRankin_spec w
  have hpsl : ((rankinWord false p : SL(2, ℤ)) : PSL(2, ℤ)) = (g : PSL(2, ℤ)) := by
    rw [← rankinList_prod_eval hspec.1, hspec.2, ← rankinWordEquivPSL_apply w]
    exact Equiv.apply_symm_apply rankinWordEquivPSL (g : PSL(2, ℤ))
  have hdiff : g⁻¹ * rankinWord false p ∈ Subgroup.center SL(2, ℤ) :=
    QuotientGroup.eq.mp hpsl.symm
  rcases sl2z_center_eq_one_or_neg_one hdiff with heq | heq
  · exact ⟨false, p, hspec.1, (inv_mul_eq_one.mp heq).symm⟩
  · refine ⟨true, p, hspec.1, ?_⟩
    rw [rankinWord_true_eq_neg hspec.1.1]
    have hmul : rankinWord false p = -g := by
      calc
        rankinWord false p = g * (g⁻¹ * rankinWord false p) := by simp
        _ = g * (-1 : SL(2, ℤ)) := by rw [heq]
        _ = -g := by simp
    rw [hmul, neg_neg]

/-- Uniqueness of Rankin's representation `(r, p)` on valid Rankin tuples `IsRankinTuple p`. -/
theorem rankinWord_injective {r₁ r₂ : Bool} {p₁ p₂ : List ℕ}
    (hp₁ : IsRankinTuple p₁) (hp₂ : IsRankinTuple p₂)
    (h : rankinWord r₁ p₁ = rankinWord r₂ p₂) : r₁ = r₂ ∧ p₁ = p₂ := by
  have hp_eq : p₁ = p₂ := by
    have hpsl1 : rankinWordEquivPSL (rankinToWord hp₁) =
        ((rankinWord false p₁ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      rw [rankinWordEquivPSL_apply]
      exact rankinList_prod_eval hp₁
    have hpsl2 : rankinWordEquivPSL (rankinToWord hp₂) =
        ((rankinWord false p₂ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      rw [rankinWordEquivPSL_apply]
      exact rankinList_prod_eval hp₂
    have hcoe : ((rankinWord false p₁ : SL(2, ℤ)) : PSL(2, ℤ)) =
        ((rankinWord false p₂ : SL(2, ℤ)) : PSL(2, ℤ)) := by
      have h1 : ((rankinWord r₁ p₁ : SL(2, ℤ)) : PSL(2, ℤ)) =
          ((rankinWord false p₁ : SL(2, ℤ)) : PSL(2, ℤ)) := by
        cases r₁
        · rfl
        · rw [rankinWord_true_eq_neg hp₁.1]
          exact QuotientGroup.eq.mpr (by simpa using neg_one_mem_center_sl2z)
      have h2 : ((rankinWord r₂ p₂ : SL(2, ℤ)) : PSL(2, ℤ)) =
          ((rankinWord false p₂ : SL(2, ℤ)) : PSL(2, ℤ)) := by
        cases r₂
        · rfl
        · rw [rankinWord_true_eq_neg hp₂.1]
          exact QuotientGroup.eq.mpr (by simpa using neg_one_mem_center_sl2z)
      rw [← h1, ← h2, h]
    have hw : rankinToWord hp₁ = rankinToWord hp₂ :=
      rankinWordEquivPSL.injective (hpsl1.trans (hcoe.trans hpsl2.symm))
    have hl : rankinList p₁ = rankinList p₂ := congrArg Monoid.CoprodI.Word.toList hw
    calc
      p₁ = wordListToRankin (rankinList p₁) := (wordListToRankin_rankinList hp₁).symm
      _ = wordListToRankin (rankinList p₂) := by rw [hl]
      _ = p₂ := wordListToRankin_rankinList hp₂
  subst hp_eq
  refine ⟨?_, rfl⟩
  cases r₁ <;> cases r₂
  · rfl
  · exfalso
    have h2 : (-1 : SL(2, ℤ)) * rankinWord false p₁ = 1 * rankinWord false p₁ := by
      rw [one_mul, neg_one_mul, ← rankinWord_true_eq_neg hp₁.1]
      exact h.symm
    exact (by decide : (-1 : SL(2, ℤ)) ≠ 1) (mul_right_cancel h2)
  · exfalso
    have h2 : (1 : SL(2, ℤ)) * rankinWord false p₁ = (-1 : SL(2, ℤ)) * rankinWord false p₁ := by
      rw [one_mul, neg_one_mul, ← rankinWord_true_eq_neg hp₁.1]
      exact h.symm
    exact (by decide : (1 : SL(2, ℤ)) ≠ -1) (mul_right_cancel h2)
  · rfl

/-- Unique Rankin word representation: every `g : SL(2, ℤ)` is uniquely represented as
`rankinWord rp.1 rp.2` for a pair `rp : Bool × List ℕ` satisfying `IsRankinTuple rp.2`. -/
theorem existsUnique_rankinWord (g : SL(2, ℤ)) :
    ∃! rp : Bool × List ℕ, IsRankinTuple rp.2 ∧ rankinWord rp.1 rp.2 = g := by
  obtain ⟨r, p, hp, hEq⟩ := exists_rankinWord g
  refine ⟨(r, p), ⟨hp, hEq⟩, ?_⟩
  rintro ⟨r', p'⟩ ⟨hp', hEq'⟩
  obtain ⟨hr, hpEq⟩ := rankinWord_injective hp' hp (hEq'.trans hEq.symm)
  exact Prod.ext hr hpEq

end RankinRepresentation

section GeneratorWords

/-- Non-unique generator word `T[q₀; q₁, ..., qₙ] = U^{q₀} V U^{q₁} V ... V U^{qₙ}` in
`SL(2, ℤ)`. -/
def wordSL2Z (q : List ℤ) : SL(2, ℤ) :=
  match q with
  | [] => 1
  | q₀ :: qs => modU ^ q₀ * (qs.map fun k ↦ modV * modU ^ k).prod

/-- Explicit definition of `wordSL2Z`. -/
theorem wordSL2Z_def (q : List ℤ) :
    wordSL2Z q =
      match q with
      | [] => 1
      | q₀ :: qs => modU ^ q₀ * (qs.map fun k ↦ modV * modU ^ k).prod := by
  rfl

/-- Evaluation of `wordSL2Z` on the empty list. -/
@[simp]
theorem wordSL2Z_nil : wordSL2Z [] = 1 := by
  rfl

/-- Evaluation of `wordSL2Z` on a nonempty list `q₀ :: qs`. -/
@[simp]
theorem wordSL2Z_cons (q₀ : ℤ) (qs : List ℤ) :
    wordSL2Z (q₀ :: qs) = modU ^ q₀ * (qs.map fun k ↦ modV * modU ^ k).prod := by
  rfl

/-- Evaluation of `wordSL2Z` on a singleton `[q₀]`. -/
theorem wordSL2Z_singleton (q₀ : ℤ) : wordSL2Z [q₀] = modU ^ q₀ := by
  simp [wordSL2Z_cons]

/-- Recursive factorization of `wordSL2Z` on lists of length at least two. -/
theorem wordSL2Z_cons_cons (q₀ q₁ : ℤ) (qs : List ℤ) :
    wordSL2Z (q₀ :: q₁ :: qs) = modU ^ q₀ * modV * wordSL2Z (q₁ :: qs) := by
  simp only [wordSL2Z_cons, List.map_cons, List.prod_cons, mul_assoc]

/-- Concatenation formula merging the trailing exponent `a` and leading exponent `b` by addition.
-/
theorem wordSL2Z_append_add (q r : List ℤ) (a b : ℤ) :
    wordSL2Z (q ++ [a]) * wordSL2Z (b :: r) = wordSL2Z (q ++ (a + b) :: r) := by
  cases q with
  | nil =>
    simp only [List.nil_append, wordSL2Z_cons, List.map_nil, List.prod_nil, mul_one,
      ← mul_assoc, ← _root_.zpow_add]
  | cons q₀ qs =>
    simp only [List.cons_append, wordSL2Z_cons, List.map_append, List.map_cons, List.map_nil,
      List.prod_append, List.prod_cons, List.prod_nil, mul_one]
    calc
      modU ^ q₀ * ((qs.map fun k ↦ modV * modU ^ k).prod * (modV * modU ^ a)) *
          (modU ^ b * (r.map fun k ↦ modV * modU ^ k).prod)
          = modU ^ q₀ * (qs.map fun k ↦ modV * modU ^ k).prod * modV *
              (modU ^ a * modU ^ b) * (r.map fun k ↦ modV * modU ^ k).prod := by
            simp only [mul_assoc]
      _ = modU ^ q₀ * ((qs.map fun k ↦ modV * modU ^ k).prod *
            (modV * modU ^ (a + b) * (r.map fun k ↦ modV * modU ^ k).prod)) := by
          rw [← _root_.zpow_add]
          simp only [mul_assoc]

/-- Concatenation formula when the right word starts with `0` (`U^0 = 1`). -/
theorem wordSL2Z_append_zero {q : List ℤ} (hq : q ≠ []) (r : List ℤ) :
    wordSL2Z q * wordSL2Z (0 :: r) = wordSL2Z (q ++ r) := by
  cases q with
  | nil => exact absurd rfl hq
  | cons q₀ qs =>
    simp only [List.cons_append, wordSL2Z_cons, zpow_zero, one_mul, List.map_append,
      List.prod_append, mul_assoc]

/-- Every element of `SL(2, ℤ)` is represented by a nonempty word `wordSL2Z q`. -/
theorem exists_wordSL2Z_eq (g : SL(2, ℤ)) :
    ∃ q : List ℤ, q ≠ [] ∧ wordSL2Z q = g := by
  let P : SL(2, ℤ) → Prop := fun x ↦ ∃ q : List ℤ, q ≠ [] ∧ wordSL2Z q = x
  have h1 : P 1 := ⟨[0], List.cons_ne_nil _ _, by simp⟩
  have hS : P ModularGroup.S :=
    ⟨[0, 0], List.cons_ne_nil _ _, by simp [modV_def]⟩
  have hSinv : P ModularGroup.S⁻¹ := by
    refine ⟨[0, 0, 0, 0], List.cons_ne_nil _ _, ?_⟩
    have h4 : ModularGroup.S ^ 4 = (1 : SL(2, ℤ)) := by
      rw [← modV_def]
      exact modV_pow_four
    have h3 : ModularGroup.S ^ 3 = ModularGroup.S⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [← pow_succ, h4])
    simpa [wordSL2Z_cons, modV_def, pow_three, mul_assoc] using h3
  have hT : P ModularGroup.T :=
    ⟨[1], List.cons_ne_nil _ _, by simp [modU_def]⟩
  have hTinv : P ModularGroup.T⁻¹ :=
    ⟨[-1], List.cons_ne_nil _ _, by simp [modU_def]⟩
  have hmul : ∀ {x y : SL(2, ℤ)}, P x → P y → P (x * y) := by
    rintro x y ⟨qx, hqx, rfl⟩ ⟨qy, hqy, rfl⟩
    obtain ⟨qinit, a, hqa⟩ := List.eq_nil_or_concat qx |>.resolve_left hqx
    cases qy with
    | nil => exact absurd rfl hqy
    | cons b r =>
      refine ⟨qinit ++ (a + b) :: r, by simp, ?_⟩
      rw [hqa, List.concat_eq_append, wordSL2Z_append_add]
  have hQ : ∀ x : SL(2, ℤ), P x ∧ P x⁻¹ := by
    intro x
    have hx : x ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
      rw [SpecialLinearGroup.SL2Z_generators]
      exact Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun y _ ↦ P y ∧ P y⁻¹) ?_ ?_ ?_ ?_ hx
    · rintro y (rfl | rfl)
      · exact ⟨hS, hSinv⟩
      · exact ⟨hT, hTinv⟩
    · exact ⟨h1, by simpa using h1⟩
    · rintro x y _ _ ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
      exact ⟨hmul hx1 hy1, by rw [_root_.mul_inv_rev]; exact hmul hy2 hx2⟩
    · rintro x _ ⟨hx1, hx2⟩
      exact ⟨hx2, by simpa using hx1⟩
  exact (hQ g).1

/-- Non-uniqueness of `wordSL2Z`: both `[0, 0, 0]` (`V^2 = -1`) and `[0, 1, 1, 1]` (`P^3 = -1`)
evaluate to `-1`. -/
theorem wordSL2Z_nonunique :
    wordSL2Z [0, 0, 0] = wordSL2Z [0, 1, 1, 1] ∧ ([0, 0, 0] : List ℤ) ≠ [0, 1, 1, 1] := by
  refine ⟨?_, by decide⟩
  have hL : wordSL2Z [0, 0, 0] = (-1 : SL(2, ℤ)) := by
    simp only [wordSL2Z_cons, zpow_zero, one_mul, mul_one, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    simpa [pow_two] using modV_sq
  have hR : wordSL2Z [0, 1, 1, 1] = (-1 : SL(2, ℤ)) := by
    simp only [wordSL2Z_cons, zpow_zero, one_mul, zpow_one, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have hP3 : (modV * modU) * (modV * modU) * (modV * modU) = modP ^ 3 := by
      rw [modP_def, pow_three, mul_assoc]
    calc
      modV * modU * (modV * modU * (modV * modU))
          = (modV * modU) * (modV * modU) * (modV * modU) := by simp only [mul_assoc]
      _ = modP ^ 3 := hP3
      _ = (-1 : SL(2, ℤ)) := modP_pow_three
  exact hL.trans hR.symm

/-- Explicit iterated Möbius action of `wordSL2Z (q₀ :: qs)` on `τ : ℍ`. -/
theorem wordSL2Z_smul_eq (q₀ : ℤ) (qs : List ℤ) (τ : ℍ) :
    wordSL2Z (q₀ :: qs) • τ =
      (modU ^ q₀) • (qs.foldr (fun k z ↦ modV • (modU ^ k) • z) τ) := by
  rw [wordSL2Z_cons, mul_smul]
  congr 1
  induction qs with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, List.foldr_cons, mul_smul, ih]

end GeneratorWords

end Papers.arxiv_2411_07552
