module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Projesh Nath Choudhury, Shivangi Yadav,
   "Sign regularity preserving linear operators", arXiv:2408.02428,
   https://arxiv.org/abs/2408.02428, DOI: https://doi.org/10.1112/blms.70209. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2408_02428.SquareSRPreservers
public import Papers.arxiv_2408_02428.RectSRPreservers

/-!
# Unified Classification of Linear Sign-Regularity Preservers (Theorem A)

Unifies the square (`m = n ≥ 3`) and rectangular (`m ≠ n`, `m, n ≥ 2`) characterizations into
Theorem A, Remark 2.16, and Remark 1.3 of Choudhury–Yadav
(`arXiv:2408.02428`):

* Preserver set `preserverSet m n S` (`P(S)`, Definition 1.1(5)).
* Complete `TFAE` characterizations `theorem_A_tfae` (`SR`, `SR_2`, and compositions from
  `srPreserverGen m n`) and `theorem_A_strict_tfae` (`SSR`, `SSR_2`, and compositions from
  `srPreserverGen m n`) for all `2 ≤ m`, `2 ≤ n` with `3 ≤ max m n`.
* Square 4-generator `TFAE` refinements `theorem_A_square_tfae` and
  `theorem_A_square_strict_tfae` omitting redundant right exchange multiplication `A ↦ A * P_n`.
* Intermediate-order coincidence `theorem_A_order_k_iff` and `theorem_A_strict_order_k_iff`
  for all `k ≥ 2` (Remark 1.3).
* Concrete intended-domain non-vacuity and separation witnesses
  `exists_nontrivial_sr_preserver_rect` and `exists_nontrivial_sr_preserver_square`.

## Source correspondence

* `SR-LPP-BLMS-R3.tex` (`arXiv:2408.02428`):
  - Definition 1.1(5) (`P(S)`) -> `preserverSet`, `mem_preserverSet_iff`
  - Theorem A (`\label{D}`, lines 127–142) & Remark `\label{SSR_proof}` (line 726) ->
    `preserves_isSignRegularOfOrder_iff`, `preserves_isSignRegular_iff`,
    `preserves_isStrictlySignRegularOfOrder_iff`, `preserves_isStrictlySignRegular_iff`,
    `theorem_A_tfae`, `theorem_A_strict_tfae`
  - Redundancy of (3)(d) when `m = n` (line 144) -> `theorem_A_square_tfae`,
    `theorem_A_square_strict_tfae`
  - Remark 1.3 (lines 195–198, general `SR_k` / `SSR_k` part) ->
    `theorem_A_order_k_iff`, `theorem_A_strict_order_k_iff`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2408_02428

open Matrix
open scoped Matrix BigOperators

/-! ### 1. Preserver set notation `P(S)` -/

section PreserverSet

/-- The set `P(S)` of linear operators on `m × n` real matrices mapping `S` onto itself. -/
def preserverSet (m n : ℕ) (S : Set (Matrix (Fin m) (Fin n) ℝ)) :
    Set (Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :=
  ({L | L '' S = S} : Set (Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ))

theorem preserverSet_def (m n : ℕ) (S : Set (Matrix (Fin m) (Fin n) ℝ)) :
    preserverSet m n S =
      ({L | L '' S = S} : Set (Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ)) := rfl

@[simp, grind =] theorem mem_preserverSet_iff (m n : ℕ)
    (S : Set (Matrix (Fin m) (Fin n) ℝ))
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L ∈ preserverSet m n S ↔ L '' S = S := Iff.rfl

end PreserverSet

/-! ### 2. Unified Theorem A, strict, and Remark 1.3 -/

section UnifiedTheoremA

/-- Every linear preserver of `m × n` sign-regular matrices of order `r` (`2 ≤ m`, `2 ≤ n`,
`3 ≤ max m n`, `2 ≤ r`) is a nonempty composition of generators in `srPreserverGen m n`. -/
theorem preserves_isSignRegularOfOrder_of_max_three_le {m n r : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n) (hr : 2 ≤ r)
    {L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ}
    (hL : L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r}) :
    IsCompOf (srPreserverGen m n) L := by
  by_cases hmn : m = n
  · subst hmn
    have hn3 : 3 ≤ m := by simpa using hmax
    exact preserves_isSignRegularOfOrder_square_of_three_le hn3 hr hL
  · exact preserves_isSignRegularOfOrder_rect_of_ne hm hn hmn hr hL

/-- Characterization of linear preservers of `m × n` sign-regular matrices of order `r`
(`2 ≤ m`, `2 ≤ n`, `3 ≤ max m n`, `2 ≤ r`). -/
theorem preserves_isSignRegularOfOrder_iff {m n r : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n) (hr : 2 ≤ r)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrder r} = {A | A.IsSignRegularOfOrder r} ↔
      IsCompOf (srPreserverGen m n) L :=
  ⟨preserves_isSignRegularOfOrder_of_max_three_le hm hn hmax hr,
   isCompOf_srPreserverGen_image_isSignRegularOfOrder⟩

/-- Characterization of linear preservers of `m × n` sign-regular matrices
(`2 ≤ m`, `2 ≤ n`, `3 ≤ max m n`). -/
theorem preserves_isSignRegular_iff {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ↔
      IsCompOf (srPreserverGen m n) L := by
  have heq : {A : Matrix (Fin m) (Fin n) ℝ | A.IsSignRegular} =
      {A | A.IsSignRegularOfOrder (min m n)} := by ext A; simp
  rw [heq]
  exact preserves_isSignRegularOfOrder_iff hm hn hmax (le_min hm hn) L

/-- Characterization of linear preservers of `m × n` strictly sign-regular matrices of order `r`
(`2 ≤ m`, `2 ≤ n`, `3 ≤ max m n`, `2 ≤ r`) via the order-`r` Gantmacher–Krein density theorem. -/
theorem preserves_isStrictlySignRegularOfOrder_iff {m n r : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n) (hr : 2 ≤ r)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsStrictlySignRegularOfOrder r} = {A | A.IsStrictlySignRegularOfOrder r} ↔
      IsCompOf (srPreserverGen m n) L :=
  ⟨fun hL ↦ preserves_isSignRegularOfOrder_of_max_three_le hm hn hmax hr
      (image_isSignRegularOfOrder_eq_of_strict hL),
   isCompOf_srPreserverGen_image_isStrictlySignRegularOfOrder⟩

/-- Characterization of linear preservers of `m × n` strictly sign-regular matrices
(`2 ≤ m`, `2 ≤ n`, `3 ≤ max m n`) via the Gantmacher–Krein density theorem. -/
theorem preserves_isStrictlySignRegular_iff {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} ↔
      IsCompOf (srPreserverGen m n) L :=
  ⟨fun hL ↦ (preserves_isSignRegular_iff hm hn hmax L).mp
      (image_isSignRegular_eq_of_strict hL),
   isCompOf_srPreserverGen_image_isStrictlySignRegular⟩

/-- Theorem A: for `2 ≤ m`, `2 ≤ n` with `3 ≤ max m n`, a linear operator `L` maps
`m × n` sign-regular (`SR`) matrices onto themselves iff `L` maps `SR_2` matrices onto themselves
iff `L` is a nonempty composition of positive diagonal equivalences, negation, left exchange
multiplication `A ↦ P_m * A`, right exchange multiplication `A ↦ A * P_n`, and (when `m = n`)
transposition `A ↦ Aᵀ`. -/
theorem theorem_A_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    [ L '' {A | A.IsSignRegular} = {A | A.IsSignRegular},
      L '' {A | A.IsSignRegularOfOrder 2} = {A | A.IsSignRegularOfOrder 2},
      IsCompOf (srPreserverGen m n) L ].TFAE := by
  tfae_have 1 ↔ 3 := preserves_isSignRegular_iff hm hn hmax L
  tfae_have 2 ↔ 3 := preserves_isSignRegularOfOrder_iff hm hn hmax (le_refl 2) L
  tfae_finish

/-- Strict counterpart of Theorem A (`\label{D}` and Remark `\label{SSR_proof}`): for `2 ≤ m`,
`2 ≤ n` with `3 ≤ max m n`, `L` maps `SSR` matrices onto themselves iff `L` maps `SSR_2` matrices
onto themselves iff `L` is a nonempty composition from `srPreserverGen m n`. -/
theorem theorem_A_strict_tfae {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (hmax : 3 ≤ max m n)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    [ L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular},
      L '' {A | A.IsStrictlySignRegularOfOrder 2} = {A | A.IsStrictlySignRegularOfOrder 2},
      IsCompOf (srPreserverGen m n) L ].TFAE := by
  tfae_have 1 ↔ 3 := preserves_isStrictlySignRegular_iff hm hn hmax L
  tfae_have 2 ↔ 3 := preserves_isStrictlySignRegularOfOrder_iff hm hn hmax (le_refl 2) L
  tfae_finish

/-- Square 4-generator refinement of Theorem A (`3 ≤ n`): right exchange multiplication
`A ↦ A * P_n` is redundant, so `SR` and `SR_2` preservers are generated by `srPreserverGenSquare n`.
-/
theorem theorem_A_square_tfae {n : ℕ} (hn : 3 ≤ n)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    [ L '' {A | A.IsSignRegular} = {A | A.IsSignRegular},
      L '' {A | A.IsSignRegularOfOrder 2} = {A | A.IsSignRegularOfOrder 2},
      IsCompOf (srPreserverGenSquare n) L ].TFAE := by
  have hn2 : 2 ≤ n := by omega
  have hmax : 3 ≤ max n n := by simpa using hn
  tfae_have 1 ↔ 3 := (preserves_isSignRegular_iff hn2 hn2 hmax L).trans
    (isCompOf_srPreserverGen_iff_square n L)
  tfae_have 2 ↔ 3 := (preserves_isSignRegularOfOrder_iff hn2 hn2 hmax (le_refl 2) L).trans
    (isCompOf_srPreserverGen_iff_square n L)
  tfae_finish

/-- Strict square 4-generator refinement of Theorem A (`3 ≤ n`): `SSR` and `SSR_2` preservers are
generated by `srPreserverGenSquare n`. -/
theorem theorem_A_square_strict_tfae {n : ℕ} (hn : 3 ≤ n)
    (L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) :
    [ L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular},
      L '' {A | A.IsStrictlySignRegularOfOrder 2} = {A | A.IsStrictlySignRegularOfOrder 2},
      IsCompOf (srPreserverGenSquare n) L ].TFAE := by
  have hn2 : 2 ≤ n := by omega
  have hmax : 3 ≤ max n n := by simpa using hn
  tfae_have 1 ↔ 3 := (preserves_isStrictlySignRegular_iff hn2 hn2 hmax L).trans
    (isCompOf_srPreserverGen_iff_square n L)
  tfae_have 2 ↔ 3 := (preserves_isStrictlySignRegularOfOrder_iff hn2 hn2 hmax (le_refl 2) L).trans
    (isCompOf_srPreserverGen_iff_square n L)
  tfae_finish

/-- Remark 1.3 (general sign-regularity part): for `2 ≤ m`, `2 ≤ n` with `3 ≤ max m n` and any
`2 ≤ k`, `L` preserves `SR_k` iff `L` preserves `SR`. -/
theorem theorem_A_order_k_iff {m n k : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmax : 3 ≤ max m n) (hk : 2 ≤ k)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsSignRegularOfOrder k} = {A | A.IsSignRegularOfOrder k} ↔
      L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} :=
  (preserves_isSignRegularOfOrder_iff hm hn hmax hk L).trans
    (preserves_isSignRegular_iff hm hn hmax L).symm

/-- Remark 1.3 (strict sign-regularity part): for `2 ≤ m`, `2 ≤ n` with `3 ≤ max m n` and any
`2 ≤ k`, `L` preserves `SSR_k` iff `L` preserves `SSR`. -/
theorem theorem_A_strict_order_k_iff {m n k : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmax : 3 ≤ max m n) (hk : 2 ≤ k)
    (L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ) :
    L '' {A | A.IsStrictlySignRegularOfOrder k} = {A | A.IsStrictlySignRegularOfOrder k} ↔
      L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} :=
  (preserves_isStrictlySignRegularOfOrder_iff hm hn hmax hk L).trans
    (preserves_isStrictlySignRegular_iff hm hn hmax L).symm

end UnifiedTheoremA

/-! ### 3. Concrete intended-domain non-vacuity and separation witnesses -/

section NonVacuityWitnesses

/-- Non-vacuity and separation witness on `3 × 2`: there exists a nontrivial linear preserver of
`SR`, `SR_2`, `SSR`, and `SSR_2` combining negation, positive diagonal scaling, and right exchange
multiplication that is distinct from `id`, `-id`, diagonal equivalences, and left/right exchange,
and does not preserve all-ones total nonnegativity `IsSignRegularWith 1`. -/
theorem exists_nontrivial_sr_preserver_rect :
    ∃ L : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ,
      L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ∧
      L '' {A | A.IsSignRegularOfOrder 2} = {A | A.IsSignRegularOfOrder 2} ∧
      L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} ∧
      L '' {A | A.IsStrictlySignRegularOfOrder 2} = {A | A.IsStrictlySignRegularOfOrder 2} ∧
      L '' {A | A.IsSignRegularWith 1} ≠ {A | A.IsSignRegularWith 1} ∧
      L ≠ LinearMap.id ∧
      (∀ d₁ d₂, L ≠ diagEquivLin d₁ d₂) := by
  let d₁ : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let d₂ : Fin 2 → ℝ := fun j ↦ (j.1 : ℝ) + 1
  have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by dsimp [d₁]; positivity
  have hd₂ : ∀ j, 0 < d₂ j := fun j ↦ by dsimp [d₂]; positivity
  let L : Matrix (Fin 3) (Fin 2) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 2) ℝ :=
    (-LinearMap.id).comp ((diagEquivLin d₁ d₂).comp (rightExchangeLin 3 2))
  have hcomp : IsCompOf (srPreserverGen 3 2) L :=
    (IsCompOf.single (by simp)).comp
      ((IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)).comp (IsCompOf.single (by simp)))
  have hmax : 3 ≤ max 3 2 := by decide
  refine ⟨L,
    (preserves_isSignRegular_iff (by decide) (by decide) hmax L).mpr hcomp,
    (preserves_isSignRegularOfOrder_iff (by decide) (by decide) hmax (by decide) L).mpr hcomp,
    (preserves_isStrictlySignRegular_iff (by decide) (by decide) hmax L).mpr hcomp,
    (preserves_isStrictlySignRegularOfOrder_iff
      (by decide) (by decide) hmax (by decide) L).mpr hcomp,
    ?_, ?_, ?_⟩
  · intro hpat
    have hmem : L (onesMatrix 3 2) ∈ L '' {A | A.IsSignRegularWith 1} :=
      ⟨onesMatrix 3 2, isSignRegularWith_onesMatrix 3 2 rfl, rfl⟩
    rw [hpat] at hmem
    have hent := (hmem.ofOrder 1).entry_nonneg (by decide) rfl 0 0
    simp [L, d₁, d₂, Fin.rev] at hent
    norm_num at hent
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 0) 1
    simp [L, d₁, d₂, Fin.rev] at h
  · intro c₁ c₂ hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 0) 1
    simp [L, d₁, d₂, Fin.rev] at h

/-- Non-vacuity and separation witness on `3 × 3`: there exists a nontrivial linear preserver of
`SR`, `SR_2`, `SSR`, and `SSR_2` combining negation, positive diagonal scaling, left exchange
multiplication, and transposition that is distinct from `id`, diagonal equivalences, and
transposition, and does not preserve `IsSignRegularWith 1`. -/
theorem exists_nontrivial_sr_preserver_square :
    ∃ L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ,
      L '' {A | A.IsSignRegular} = {A | A.IsSignRegular} ∧
      L '' {A | A.IsSignRegularOfOrder 2} = {A | A.IsSignRegularOfOrder 2} ∧
      L '' {A | A.IsStrictlySignRegular} = {A | A.IsStrictlySignRegular} ∧
      L '' {A | A.IsStrictlySignRegularOfOrder 2} = {A | A.IsStrictlySignRegularOfOrder 2} ∧
      L '' {A | A.IsSignRegularWith 1} ≠ {A | A.IsSignRegularWith 1} ∧
      L ≠ LinearMap.id ∧
      (∀ d₁ d₂, L ≠ diagEquivLin d₁ d₂) ∧
      L ≠ castTransposeLin rfl := by
  let d₁ : Fin 3 → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let d₂ : Fin 3 → ℝ := fun j ↦ (j.1 : ℝ) + 1
  have hd₁ : ∀ i, 0 < d₁ i := fun i ↦ by dsimp [d₁]; positivity
  have hd₂ : ∀ j, 0 < d₂ j := fun j ↦ by dsimp [d₂]; positivity
  let L : Matrix (Fin 3) (Fin 3) ℝ →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    (-LinearMap.id).comp
      ((diagEquivLin d₁ d₂).comp ((leftExchangeLin 3 3).comp (castTransposeLin rfl)))
  have hcomp : IsCompOf (srPreserverGenSquare 3) L :=
    (IsCompOf.single (by simp)).comp
      ((IsCompOf.single (Or.inl ⟨d₁, d₂, hd₁, hd₂, rfl⟩)).comp
        ((IsCompOf.single (by simp)).comp (IsCompOf.single (by simp))))
  have htfae := theorem_A_square_tfae (by decide) L
  have hstfae := theorem_A_square_strict_tfae (by decide) L
  refine ⟨L,
    (htfae.out 3 1).mp hcomp,
    (htfae.out 3 2).mp hcomp,
    (hstfae.out 3 1).mp hcomp,
    (hstfae.out 3 2).mp hcomp,
    ?_, ?_, ?_, ?_⟩
  · intro hpat
    have hmem : L (onesMatrix 3 3) ∈ L '' {A | A.IsSignRegularWith 1} :=
      ⟨onesMatrix 3 3, isSignRegularWith_onesMatrix 3 3 rfl, rfl⟩
    rw [hpat] at hmem
    have hent := (hmem.ofOrder 1).entry_nonneg (by decide) rfl 0 0
    simp [L, d₁, d₂, Fin.rev] at hent
    norm_num at hent
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 0
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h
  · intro c₁ c₂ hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 0
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h
  · intro hEq
    have h := congrFun (congrFun (congrArg (fun T ↦ T (Matrix.single 0 0 1)) hEq) 2) 0
    simp [L, d₁, d₂, Fin.rev] at h
    norm_num at h

end NonVacuityWitnesses

end Papers.arxiv_2408_02428
