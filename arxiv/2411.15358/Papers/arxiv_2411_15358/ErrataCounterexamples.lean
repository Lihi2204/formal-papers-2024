module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imed Basdouri, Bouzid Mosbahi, "Rota-type
   operators on 2-dimensional dendriform algebras", arXiv:2411.15358,
   https://arxiv.org/abs/2411.15358. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_15358.Algebras

/-!
# Explicit Counterexamples for Source Discrepancies

Genuine-carrier (`Vec2 ℂ →ₗ[ℂ] Vec2 ℂ` on `dend2_1 ℂ .. dend2_12 ℂ`) counterexamples refuting the
false claims in Section 1, Theorem 1.1, Theorem 2.2, Table 1, Table 2, Theorem 2.3, Table 3,
Table 4, and Table 5 of `main.tex` (`arXiv:2411.15358`).
-/

namespace Papers.arxiv_2411_15358

open DendriformAlgebra hiding Equiv

public section

section Helpers

private theorem linOpOfMat_neg_id_isRotaBaxter_one (A : DendriformAlgebra ℂ (Vec2 ℂ)) :
    IsRotaBaxter A 1 (linOpOfMat (-1) 0 0 (-1)) := by
  have h : (linOpOfMat (-1) 0 0 (-1) : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) = -LinearMap.id := by
    ext u i; fin_cases i <;> simp
  rw [h]
  exact isRotaBaxter_neg_id A

private theorem linOpOfMat_neg_id_ne_zero :
    (linOpOfMat (-1) 0 0 (-1) : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) ≠ 0 := by
  intro h
  have h0 := congr_fun (LinearMap.congr_fun h (e₁ ℂ)) 0
  simp at h0

private theorem not_isRotaBaxter_of_prec {A : DendriformAlgebra ℂ (Vec2 ℂ)} {lam : ℂ}
    {P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ} (u v : Vec2 ℂ) (k : Fin 2)
    (hne : A.prec (P u) (P v) k ≠
      P (A.prec (P u) v + A.prec u (P v) + lam • A.prec u v) k) :
    ¬ IsRotaBaxter A lam P :=
  fun h ↦ hne (congr_fun (h.prec_eq u v) k)

private theorem not_isRotaBaxter_of_succ {A : DendriformAlgebra ℂ (Vec2 ℂ)} {lam : ℂ}
    {P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ} (u v : Vec2 ℂ) (k : Fin 2)
    (hne : A.succ (P u) (P v) k ≠
      P (A.succ (P u) v + A.succ u (P v) + lam • A.succ u v) k) :
    ¬ IsRotaBaxter A lam P :=
  fun h ↦ hne (congr_fun (h.succ_eq u v) k)

private theorem not_isReynolds_of_prec {A : DendriformAlgebra ℂ (Vec2 ℂ)}
    {P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ} (u v : Vec2 ℂ) (k : Fin 2)
    (hne : A.prec (P u) (P v) k ≠
      P (A.prec u (P v) + A.prec (P u) v - A.prec (P u) (P v)) k) :
    ¬ IsReynolds A P :=
  fun h ↦ hne (congr_fun (h.prec_eq u v) k)

private theorem not_isReynolds_of_succ {A : DendriformAlgebra ℂ (Vec2 ℂ)}
    {P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ} (u v : Vec2 ℂ) (k : Fin 2)
    (hne : A.succ (P u) (P v) k ≠
      P (A.succ u (P v) + A.succ (P u) v - A.succ (P u) (P v)) k) :
    ¬ IsReynolds A P :=
  fun h ↦ hne (congr_fun (h.succ_eq u v) k)

private theorem not_isAveraging_of_prec_left {A : DendriformAlgebra ℂ (Vec2 ℂ)}
    {P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ} (u v : Vec2 ℂ) (k : Fin 2)
    (hne : A.prec (P u) (P v) k ≠ P (A.prec (P u) v) k) :
    ¬ IsAveraging A P :=
  fun h ↦ hne (congr_fun (h.prec_left u v) k)

private theorem not_isAveraging_of_succ_left {A : DendriformAlgebra ℂ (Vec2 ℂ)}
    {P : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ} (u v : Vec2 ℂ) (k : Fin 2)
    (hne : A.succ (P u) (P v) k ≠ P (A.succ (P u) v) k) :
    ¬ IsAveraging A P :=
  fun h ↦ hne (congr_fun (h.succ_left u v) k)

end Helpers

section Section1AndTheorem1_1

/-- Trivial two-dimensional zero dendriform algebra on `Vec2 ℂ` (`u ≺ v = 0`, `u ≻ v = 0`). -/
def zeroDend2 : DendriformAlgebra ℂ (Vec2 ℂ) where
  prec := 0
  succ := 0
  prec_prec' _ _ _ := by simp
  prec_succ' _ _ _ := by simp
  succ_succ' _ _ _ := by simp

@[simp]
theorem zeroDend2_prec (u v : Vec2 ℂ) : zeroDend2.prec u v = 0 := by simp [zeroDend2]

@[simp]
theorem zeroDend2_succ (u v : Vec2 ℂ) : zeroDend2.succ u v = 0 := by simp [zeroDend2]

/-- Counterexample witnessing non-exhaustiveness of `dend2OfFamily`: `zeroDend2` is a
two-dimensional complex dendriform algebra not isomorphic to any `dend2OfFamily f`. -/
theorem erratum_thm1_1_not_exhaustive :
    ∀ f : Dend2Family ℂ, IsEmpty (DendriformAlgebra.Equiv zeroDend2 (dend2OfFamily f)) := by
  intro f
  refine ⟨fun e ↦ ?_⟩
  have hzero : ∀ u v : Vec2 ℂ, (dend2OfFamily f).prec u v = 0 := by
    intro u v
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, ← e.map_prec]
    simp
  cases f with
  | d1 | d2 _ | d3 | d6 | d8 | d9 | d10 | d12 =>
    have h0 := congr_fun (hzero (e₁ ℂ) (e₁ ℂ)) 0
    have h1 := congr_fun (hzero (e₁ ℂ) (e₁ ℂ)) 1
    simp at h0 h1
  | d4 | d5 | d11 =>
    have h1 := congr_fun (hzero (e₂ ℂ) (e₁ ℂ)) 1
    simp at h1
  | d7 =>
    have h1 := congr_fun (hzero (e₂ ℂ) (e₂ ℂ)) 1
    simp at h1

/-- Counterexample refuting the literal `\prec` typo in eq. (5) (`main.tex:150, 426`):
`linOpOfMat (-1) 0 0 (-1)` is a weight-`1` Rota–Baxter operator on `dend2_1 ℂ`, yet fails
the literal `\succ`-equation with `+ (1 : ℂ) • (dend2_1 ℂ).prec u v` at `(e₁ ℂ, e₁ ℂ)`. -/
theorem erratum_eq5_literal_prec_fails :
    IsRotaBaxter (dend2_1 ℂ) 1 (linOpOfMat (-1) 0 0 (-1)) ∧
      ¬ (∀ u v : Vec2 ℂ,
        let P := linOpOfMat (-1) 0 0 (-1)
        (dend2_1 ℂ).succ (P u) (P v) =
          P ((dend2_1 ℂ).succ (P u) v + (dend2_1 ℂ).succ u (P v) +
            (1 : ℂ) • (dend2_1 ℂ).prec u v)) := by
  refine ⟨linOpOfMat_neg_id_isRotaBaxter_one (dend2_1 ℂ), fun h ↦ ?_⟩
  have h11 := congr_fun (h (e₁ ℂ) (e₁ ℂ)) 0
  simp at h11

/-- Counterexample showing a weight-`0` Rota–Baxter operator need not have weight `1`:
`linOpOfMat 0 1 0 0` is Rota–Baxter of weight `0` on `dend2_1 ℂ`, yet not of weight `1`. -/
theorem erratum_line152_rb0_not_rb1 :
    IsRotaBaxter (dend2_1 ℂ) 0 (linOpOfMat 0 1 0 0) ∧
      ¬ IsRotaBaxter (dend2_1 ℂ) 1 (linOpOfMat 0 1 0 0) := by
  refine ⟨?_, not_isRotaBaxter_of_prec (e₁ ℂ) (e₁ ℂ) 1 (by simp)⟩
  rw [isRotaBaxter_iff_basis (dend2_1 ℂ) (stdBasis2 ℂ)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

end Section1AndTheorem1_1

section Theorem2_2

/-- Witness showing `-id = linOpOfMat (-1) 0 0 (-1)` is a nonzero Rota–Baxter operator of
weight `1` on `dend2_1 ℂ`. -/
theorem erratum_thm2_2_nonzero_rbOne :
    IsRotaBaxter (dend2_1 ℂ) 1 (linOpOfMat (-1) 0 0 (-1)) ∧
      (linOpOfMat (-1) 0 0 (-1) : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) ≠ 0 :=
  ⟨linOpOfMat_neg_id_isRotaBaxter_one (dend2_1 ℂ), linOpOfMat_neg_id_ne_zero⟩

end Theorem2_2

section Table1

/-- Counterexample for `dend2_3 ℂ` at weight `0`: `linOpOfMat (-1) (-1) 1 1` is a Rota–Baxter
operator of weight `0` outside the upper-triangular family `linOpOfMat 0 a₁₂ 0 0`, while
`linOpOfMat 0 1 0 0` (`a₂₂ = 0`) is also admissible despite the Table 1 `a₂₂ ≠ 0` note. -/
theorem erratum_table1_dend2_3_extra :
    IsRotaBaxter (dend2_3 ℂ) 0 (linOpOfMat (-1) (-1) 1 1) ∧
      IsRotaBaxter (dend2_3 ℂ) 0 (linOpOfMat 0 1 0 0) ∧
      ∀ a₁₂ : ℂ,
        (linOpOfMat (-1) (-1) 1 1 : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) ≠ linOpOfMat 0 a₁₂ 0 0 := by
  refine ⟨?_, ?_, fun a₁₂ h ↦ ?_⟩
  · rw [isRotaBaxter_iff_basis (dend2_3 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isRotaBaxter_iff_basis (dend2_3 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · have h0 := congr_fun (LinearMap.congr_fun h (e₁ ℂ)) 0
    simp at h0

/-- Counterexample for `dend2_4 ℂ` at weight `0`: `linOpOfMat 1 0 0 0` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_4_spurious :
    ¬ IsRotaBaxter (dend2_4 ℂ) 0 (linOpOfMat 1 0 0 0) :=
  not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp)

/-- Counterexamples for `dend2_5 ℂ` at weight `0`: `linOpOfMat 1 0 0 0` fails weight-`0`
Rota–Baxter, whereas `linOpOfMat (-1) (-1) 1 1` is a weight-`0` Rota–Baxter operator. -/
theorem erratum_table1_dend2_5_spurious_and_extra :
    (¬ IsRotaBaxter (dend2_5 ℂ) 0 (linOpOfMat 1 0 0 0)) ∧
      IsRotaBaxter (dend2_5 ℂ) 0 (linOpOfMat (-1) (-1) 1 1) := by
  refine ⟨not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp), ?_⟩
  rw [isRotaBaxter_iff_basis (dend2_5 ℂ) (stdBasis2 ℂ)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- Counterexample for `dend2_6 ℂ` at weight `0`: `linOpOfMat 0 0 0 1` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_6_spurious :
    ¬ IsRotaBaxter (dend2_6 ℂ) 0 (linOpOfMat 0 0 0 1) :=
  not_isRotaBaxter_of_succ (e₂ ℂ) (e₂ ℂ) 1 (by simp)

/-- Counterexamples for `dend2_7 ℂ` at weight `0`: neither `linOpOfMat 1 0 0 0` nor
`linOpOfMat 1 1 0 0` is a Rota–Baxter operator of weight `0`. -/
theorem erratum_table1_dend2_7_spurious :
    (¬ IsRotaBaxter (dend2_7 ℂ) 0 (linOpOfMat 1 0 0 0)) ∧
      (¬ IsRotaBaxter (dend2_7 ℂ) 0 (linOpOfMat 1 1 0 0)) :=
  ⟨not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp),
   not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp)⟩

/-- Counterexample for `dend2_8 ℂ` at weight `0`: `linOpOfMat (-1) (-1) 1 1` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_8_spurious :
    ¬ IsRotaBaxter (dend2_8 ℂ) 0 (linOpOfMat (-1) (-1) 1 1) :=
  not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp)

/-- Counterexample for `dend2_9 ℂ` at weight `0`: `linOpOfMat (-1) (-1) 1 1` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_9_spurious :
    ¬ IsRotaBaxter (dend2_9 ℂ) 0 (linOpOfMat (-1) (-1) 1 1) :=
  not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp)

/-- Counterexample for `dend2_10 ℂ` at weight `0`: `linOpOfMat 1 1 0 0` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_10_spurious :
    ¬ IsRotaBaxter (dend2_10 ℂ) 0 (linOpOfMat 1 1 0 0) :=
  not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp)

/-- Counterexample for `dend2_11 ℂ` at weight `0`: `linOpOfMat 1 0 0 0` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_11_spurious :
    ¬ IsRotaBaxter (dend2_11 ℂ) 0 (linOpOfMat 1 0 0 0) :=
  not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp)

/-- Counterexample for `dend2_12 ℂ` at weight `0`: `linOpOfMat 0 0 1 0` is not a Rota–Baxter
operator of weight `0`. -/
theorem erratum_table1_dend2_12_spurious :
    ¬ IsRotaBaxter (dend2_12 ℂ) 0 (linOpOfMat 0 0 1 0) :=
  not_isRotaBaxter_of_succ (e₂ ℂ) (e₂ ℂ) 0 (by simp)

end Table1

section Table2

/-- Counterexamples for `dend2_2 (0 : ℂ)` at weight `1`: `linOpOfMat 0 (-1) 0 1` fails weight-`1`
Rota–Baxter, whereas `linOpOfMat (-1) 0 0 (-1)` is a weight-`1` Rota–Baxter operator. -/
theorem erratum_table2_dend2_2 :
    (¬ IsRotaBaxter (dend2_2 (0 : ℂ)) 1 (linOpOfMat 0 (-1) 0 1)) ∧
      IsRotaBaxter (dend2_2 (0 : ℂ)) 1 (linOpOfMat (-1) 0 0 (-1)) :=
  ⟨not_isRotaBaxter_of_prec (e₁ ℂ) (e₁ ℂ) 1 (by simp),
   linOpOfMat_neg_id_isRotaBaxter_one (dend2_2 (0 : ℂ))⟩

/-- Counterexamples for `dend2_3 ℂ` at weight `1`: `linOpOfMat (-1) (-1) 1 1` fails weight-`1`
Rota–Baxter, whereas `linOpOfMat (-1) 0 0 (-1)` is a weight-`1` Rota–Baxter operator. -/
theorem erratum_table2_dend2_3 :
    (¬ IsRotaBaxter (dend2_3 ℂ) 1 (linOpOfMat (-1) (-1) 1 1)) ∧
      IsRotaBaxter (dend2_3 ℂ) 1 (linOpOfMat (-1) 0 0 (-1)) :=
  ⟨not_isRotaBaxter_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp),
   linOpOfMat_neg_id_isRotaBaxter_one (dend2_3 ℂ)⟩

/-- Counterexamples for `dend2_5 ℂ` at weight `1`: `linOpOfMat (-1) (-1) 1 1` fails weight-`1`
Rota–Baxter, whereas `linOpOfMat (-1) 0 0 (-1)` is a weight-`1` Rota–Baxter operator. -/
theorem erratum_table2_dend2_5 :
    (¬ IsRotaBaxter (dend2_5 ℂ) 1 (linOpOfMat (-1) (-1) 1 1)) ∧
      IsRotaBaxter (dend2_5 ℂ) 1 (linOpOfMat (-1) 0 0 (-1)) :=
  ⟨not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp),
   linOpOfMat_neg_id_isRotaBaxter_one (dend2_5 ℂ)⟩

/-- Witness showing `-id` is a nonzero Rota–Baxter operator of weight `1` on each of the eight
algebras `dend2_4 ℂ` and `dend2_6 ℂ .. dend2_12 ℂ`. -/
theorem erratum_table2_neg_id_nonzero
    (A : DendriformAlgebra ℂ (Vec2 ℂ))
    (hA : A ∈ [dend2_4 ℂ, dend2_6 ℂ, dend2_7 ℂ, dend2_8 ℂ,
      dend2_9 ℂ, dend2_10 ℂ, dend2_11 ℂ, dend2_12 ℂ]) :
    IsRotaBaxter A 1 (linOpOfMat (-1) 0 0 (-1)) ∧
      (linOpOfMat (-1) 0 0 (-1) : Vec2 ℂ →ₗ[ℂ] Vec2 ℂ) ≠ 0 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hA
  rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨linOpOfMat_neg_id_isRotaBaxter_one _, linOpOfMat_neg_id_ne_zero⟩

/-- Witness showing diagonal matrices `linOpOfMat (-1) 0 0 0` and `linOpOfMat 0 0 0 (-1)` fail
to be weight-`1` Rota–Baxter operators on `dend2_8 ℂ` and `dend2_10 ℂ`. -/
theorem erratum_table2_dend2_8_10_diag_fail :
    (¬ IsRotaBaxter (dend2_8 ℂ) 1 (linOpOfMat (-1) 0 0 0)) ∧
      (¬ IsRotaBaxter (dend2_8 ℂ) 1 (linOpOfMat 0 0 0 (-1))) ∧
      (¬ IsRotaBaxter (dend2_10 ℂ) 1 (linOpOfMat (-1) 0 0 0)) ∧
      (¬ IsRotaBaxter (dend2_10 ℂ) 1 (linOpOfMat 0 0 0 (-1))) :=
  ⟨not_isRotaBaxter_of_prec (e₁ ℂ) (e₁ ℂ) 1 (by simp),
   not_isRotaBaxter_of_prec (e₁ ℂ) (e₁ ℂ) 1 (by simp),
   not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 1 (by simp),
   not_isRotaBaxter_of_succ (e₁ ℂ) (e₁ ℂ) 1 (by simp)⟩

end Table2

section Theorem2_3AndTable3

/-- Counterexamples for Reynolds operators on `dend2_1 ℂ`: `linOpOfMat 2 0 0 0` and
`linOpOfMat 2 0 0 2` fail, whereas `linOpOfMat 1 0 0 2` is a Reynolds operator. -/
theorem erratum_thm2_3_reynolds_dend2_1 :
    (¬ IsReynolds (dend2_1 ℂ) (linOpOfMat 2 0 0 0)) ∧
      (¬ IsReynolds (dend2_1 ℂ) (linOpOfMat 2 0 0 2)) ∧
      IsReynolds (dend2_1 ℂ) (linOpOfMat 1 0 0 2) := by
  refine ⟨not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num), ?_⟩
  rw [isReynolds_iff_basis (dend2_1 ℂ) (stdBasis2 ℂ)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

/-- Counterexamples for Reynolds operators on `dend2_2 (0 : ℂ) .. dend2_12 ℂ`: non-Reynolds
matrices and non-trivial admissible Reynolds operators outside diagonal-scalar families. -/
theorem erratum_table3_reynolds_spurious :
    (¬ IsReynolds (dend2_2 (0 : ℂ)) (linOpOfMat 2 1 0 2)) ∧
    (¬ IsReynolds (dend2_3 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_3 ℂ) (linOpOfMat 2 0 0 2)) ∧
    (¬ IsReynolds (dend2_4 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_5 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_5 ℂ) (linOpOfMat 2 0 0 2)) ∧
    (¬ IsReynolds (dend2_6 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_7 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_9 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_11 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_12 ℂ) (linOpOfMat 2 0 0 0)) ∧
    (¬ IsReynolds (dend2_8 ℂ) (linOpOfMat 2 2 0 0)) ∧
    (¬ IsReynolds (dend2_10 ℂ) (linOpOfMat 2 2 0 0)) ∧
    IsReynolds (dend2_2 (0 : ℂ)) (linOpOfMat 3 0 0 (-3)) ∧
    IsReynolds (dend2_3 ℂ) (linOpOfMat 1 1 0 2) ∧
    IsReynolds (dend2_4 ℂ) (linOpOfMat 1 0 0 2) ∧
    IsReynolds (dend2_5 ℂ) (linOpOfMat 1 1 0 2) ∧
    IsReynolds (dend2_11 ℂ) (linOpOfMat 1 0 0 2) ∧
    IsReynolds (dend2_12 ℂ) (linOpOfMat 1 0 0 2) := by
  refine ⟨not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 1 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_prec (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    not_isReynolds_of_succ (e₁ ℂ) (e₁ ℂ) 0 (by simp; norm_num),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isReynolds_iff_basis (dend2_2 (0 : ℂ)) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp; norm_num
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isReynolds_iff_basis (dend2_3 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isReynolds_iff_basis (dend2_4 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isReynolds_iff_basis (dend2_5 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isReynolds_iff_basis (dend2_11 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isReynolds_iff_basis (dend2_12 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

end Theorem2_3AndTable3

section Table4

/-- Witness showing `linOpOfMat 1 0 0 0` (`a₁₂ = 0`) is a Nijenhuis operator on `dend2_7 ℂ` and
`dend2_9 ℂ`. -/
theorem erratum_table4_nijenhuis_a12_zero :
    IsNijenhuis (dend2_7 ℂ) (linOpOfMat 1 0 0 0) ∧
      IsNijenhuis (dend2_9 ℂ) (linOpOfMat 1 0 0 0) := by
  refine ⟨?_, ?_⟩
  · rw [isNijenhuis_iff_basis (dend2_7 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · rw [isNijenhuis_iff_basis (dend2_9 ℂ) (stdBasis2 ℂ)]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
    · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

end Table4

section Table5

/-- Counterexamples showing spurious averaging operator candidates on `dend2_4 ℂ`, `dend2_8 ℂ`,
`dend2_9 ℂ`, `dend2_10 ℂ`, and `dend2_12 ℂ`, together with the valid `a₂₂ = 0` operator
`linOpOfMat 0 1 0 0` on `dend2_2 (0 : ℂ)`. -/
theorem erratum_table5_averaging_spurious :
    (¬ IsAveraging (dend2_4 ℂ) (linOpOfMat 1 0 0 2)) ∧
    (¬ IsAveraging (dend2_4 ℂ) (linOpOfMat 0 1 0 1)) ∧
    (¬ IsAveraging (dend2_8 ℂ) (linOpOfMat 0 0 1 1)) ∧
    (¬ IsAveraging (dend2_9 ℂ) (linOpOfMat 0 0 1 1)) ∧
    (¬ IsAveraging (dend2_9 ℂ) (linOpOfMat 0 0 0 1)) ∧
    (¬ IsAveraging (dend2_10 ℂ) (linOpOfMat 0 0 0 1)) ∧
    (¬ IsAveraging (dend2_12 ℂ) (linOpOfMat 1 1 0 1)) ∧
    (¬ IsAveraging (dend2_12 ℂ) (linOpOfMat 0 0 1 0)) ∧
    IsAveraging (dend2_2 (0 : ℂ)) (linOpOfMat 0 1 0 0) := by
  refine ⟨not_isAveraging_of_prec_left (e₂ ℂ) (e₁ ℂ) 1 (by simp),
    not_isAveraging_of_prec_left (e₁ ℂ) (e₁ ℂ) 1 (by simp),
    not_isAveraging_of_prec_left (e₂ ℂ) (e₁ ℂ) 0 (by simp),
    not_isAveraging_of_prec_left (e₂ ℂ) (e₁ ℂ) 0 (by simp),
    not_isAveraging_of_succ_left (e₂ ℂ) (e₁ ℂ) 1 (by simp),
    not_isAveraging_of_succ_left (e₂ ℂ) (e₁ ℂ) 1 (by simp),
    not_isAveraging_of_succ_left (e₁ ℂ) (e₁ ℂ) 1 (by simp),
    not_isAveraging_of_prec_left (e₂ ℂ) (e₂ ℂ) 0 (by simp), ?_⟩
  rw [isAveraging_iff_basis (dend2_2 (0 : ℂ)) (stdBasis2 ℂ)]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp
  · fin_cases i <;> fin_cases j <;> ext k <;> fin_cases k <;> simp

end Table5

end

end Papers.arxiv_2411_15358
