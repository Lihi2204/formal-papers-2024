module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Shahbaz, Madhu N. Belur, Chayan
   Bhawal, Debasattam Pal, "Optimal k-centers of a graph: a control-theoretic approach",
   arXiv:2406.05512, https://arxiv.org/abs/2406.05512. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05512.Defs
public import Papers.arxiv_2406_05512.PathCharpoly

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Perturbed Path-Graph Characteristic Polynomials and Perturbation Coefficients

This module establishes the exact characteristic polynomials of single-port and double-port
diagonal perturbations of `(pathGraph n).lapMatrix ℝ`, their polynomial expansions in `ε`, the
constant and linear coefficients of the perturbation polynomials, and compiling
counterexamples for Section 4 of `arXiv:2406.05512v1`, proved under standard Lean axioms.

## Main declarations

- **Perturbed characteristic polynomials**: `paperPsi`, `paperPsiNeg`,
  `charpoly_pathGraph_single_perturb`, `charpoly_pathGraph_single_perturb_interior`,
  `charpoly_perturbedLaplacian_pathGraph_single`,
  `charpoly_perturbedLaplacian_pathGraph_single_interior`,
  `charpoly_pathGraph_double_perturb`, `charpoly_pathGraph_double_perturb_interior`,
  `charpoly_perturbedLaplacian_pathGraph_double`,
  `charpoly_perturbedLaplacian_pathGraph_double_interior`.
- **Perturbed-path errata counterexamples**:
  `not_charpoly_pathGraph_single_perturb_paper_psi2`,
  `not_charpoly_pathGraph_single_perturb_boundary_n3`,
  `not_charpoly_pathGraph_double_perturb_paper`, `not_charpoly_eq_of_opposite_eps_sign`.
- **Perturbation `ε`-expansions & low-degree coefficients**: `pathSinglePerturbB`,
  `charpoly_perturbedLaplacian_pathGraph_singleton`, `pathSinglePerturbB_coeff_zero`,
  `pathSinglePerturbB_coeff_one`, `charpoly_perturbedLaplacian_pathGraph_singleton_odd`,
  `pathDoublePerturbB`, `pathDoublePerturbC`, `pathDoubleOptCenterLeft`,
  `pathDoubleOptCenterRight`, `charpoly_perturbedLaplacian_pathGraph_pair`,
  `pathDoublePerturbB_coeff_zero`, `pathDoublePerturbB_coeff_one`,
  `pathDoublePerturbC_coeff_zero`, `charpoly_perturbedLaplacian_pathGraph_pair_even`.

## Source correspondence

Corresponds to `proofs.tex`:
`\label{prp:characteristic:path:perturb}`, `\label{prp:characteristic:path:perturb:2}`,
`\label{lem:perturb:epsi:num:den}`, and `\label{lem:perturb:epsi:num:den:two}`.

## Formalization notes

- `\label{prp:characteristic:path:perturb}` (`proofs.tex`, lines 140--148, Eq. (11)):
  `\psi_2` omits `- 1`, and boundary vertices (`p = 1` or `n`) require degree `1 + \epsilon`
  and `\psi_{-1} = 0` (`not_charpoly_pathGraph_single_perturb_paper_psi2`,
  `not_charpoly_pathGraph_single_perturb_boundary_n3`).
- `\label{prp:characteristic:path:perturb:2}` (`proofs.tex`, lines 151--165, Eq. (12)): the
  middle block uses `paperPsi` rather than interior `pathInteriorPhi`, and `\psi_2` omits
  `- 1` (`not_charpoly_pathGraph_double_perturb_paper`).
- `\label{lem:perturb:epsi:num:den}` (`proofs.tex`, line 176, Eq. (13)): Eq. (13) writes
  `+ \epsilon e_j e_j^T` inside `\det(sI - L_n + \epsilon e_j e_j^T)` instead of
  `- \epsilon e_j e_j^T` (`not_charpoly_eq_of_opposite_eps_sign`).
-/

public section

open scoped BigOperators Polynomial

namespace Papers.arxiv_2406_05512

open Matrix Polynomial SimpleGraph

/-! ### 1. Perturbed-Path Characteristic Polynomials and Boundary Minor Counterexamples -/

section PerturbedPath

/-- Modified boundary polynomial sequence setting `ψ_2(s) = (s - 1)(s - 2)` instead of
`(s - 1)(s - 2) - 1`, used to formalize the boundary-minor counterexamples. -/
noncomputable def paperPsi : ℕ → ℝ[X]
  | 0 => 1
  | 1 => Polynomial.X - 1
  | 2 => (Polynomial.X - 1) * (Polynomial.X - 2)
  | m + 3 => (Polynomial.X - 2) * paperPsi (m + 2) - paperPsi (m + 1)

/-- Value of `paperPsi` at `0`. -/
@[simp] theorem paperPsi_zero : paperPsi 0 = 1 := by rfl

/-- Value of `paperPsi` at `1`. -/
@[simp] theorem paperPsi_one : paperPsi 1 = Polynomial.X - 1 := by rfl

/-- Value of `paperPsi` at `2`. -/
@[simp] theorem paperPsi_two : paperPsi 2 = (Polynomial.X - 1) * (Polynomial.X - 2) := by rfl

/-- Recurrence step for `paperPsi` at `m + 3`. -/
@[simp] theorem paperPsi_add_three (m : ℕ) :
    paperPsi (m + 3) = (Polynomial.X - 2) * paperPsi (m + 2) - paperPsi (m + 1) := by rfl

/-- Explicit value of `paperPsi 3`. -/
theorem paperPsi_three :
    paperPsi 3 = (Polynomial.X - 2) * ((Polynomial.X - 1) * (Polynomial.X - 2)) -
      (Polynomial.X - 1) := by rfl

/-- `ℤ`-indexed extension of `paperPsi`, taking value `0` on negative integers. -/
noncomputable def paperPsiNeg (k : ℤ) : ℝ[X] :=
  if 0 ≤ k then paperPsi k.toNat else 0

/-- Definitional unfolding of `paperPsiNeg`. -/
theorem paperPsiNeg_def (k : ℤ) :
    paperPsiNeg k = if 0 ≤ k then paperPsi k.toNat else 0 := by rfl

/-- Value of `paperPsiNeg` at a nonnegative integer `(m : ℤ)`. -/
@[simp]
theorem paperPsiNeg_ofNat (m : ℕ) : paperPsiNeg (m : ℤ) = paperPsi m := by
  simp [paperPsiNeg_def]

/-- Value of `paperPsiNeg` at a negative integer `k < 0`. -/
@[simp]
theorem paperPsiNeg_neg (k : ℤ) (hk : k < 0) : paperPsiNeg k = 0 := by
  simp [paperPsiNeg_def, not_le.mpr hk]

private lemma tridiag_apply {R : Type*} [Zero R] {m : ℕ} (a : Fin m → R)
    (b c : Fin (m - 1) → R) (i j : Fin m) :
    Matrix.tridiag m a b c i j =
      if i = j then a i
      else if h₁ : i.1 + 1 = j.1 then c ⟨i.1, by omega⟩
      else if h₂ : j.1 + 1 = i.1 then b ⟨j.1, by omega⟩
      else 0 := by
  rw [Matrix.tridiag_def, Matrix.of_apply]

private lemma seqCharpoly_eq_pathBoundaryPsi {d : ℕ → ℝ} {m : ℕ}
    (hd : ∀ i < m, d i = if i = 0 then 1 else 2) :
    seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) m = pathBoundaryPsi m := by
  rw [pathBoundaryPsi_eq_seqCharpoly]
  exact seqCharpoly_congr_of_lt hd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma seqCharpoly_eq_pathBoundaryPsi_rev {d : ℕ → ℝ} {m : ℕ}
    (hd : ∀ i < m, d i = if i + 1 = m then 1 else 2) :
    seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) m = pathBoundaryPsi m := by
  rw [← pathBoundaryPsi_rev_eq]
  exact seqCharpoly_congr_of_lt hd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma seqCharpoly_eq_pathInteriorPhi {d : ℕ → ℝ} {m : ℕ} (hd : ∀ i < m, d i = 2) :
    seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) m = pathInteriorPhi m := by
  rw [pathInteriorPhi_eq_seqCharpoly]
  exact seqCharpoly_congr_of_lt hd (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma ite_psi_term {m : ℕ} {q P : ℝ[X]} (hq : 1 ≤ m → q = pathBoundaryPsi (m - 1)) :
    (if 1 ≤ m then Polynomial.C ((-1 : ℝ) * -1) * q * P else 0) =
      pathBoundaryPsiNeg ((m : ℤ) - 1) * P := by
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hq hm,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, pathBoundaryPsiNeg_ofNat]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, pathBoundaryPsiNeg_neg _ (by omega)]; simp

private lemma ite_psi_term_right {m : ℕ} {P q : ℝ[X]}
    (hq : 1 ≤ m → q = pathBoundaryPsi (m - 1)) :
    (if 1 ≤ m then Polynomial.C ((-1 : ℝ) * -1) * P * q else 0) =
      P * pathBoundaryPsiNeg ((m : ℤ) - 1) := by
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hq hm,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, pathBoundaryPsiNeg_ofNat]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, pathBoundaryPsiNeg_neg _ (by omega)]; simp

private lemma ite_phi_term_right {m : ℕ} {P q : ℝ[X]}
    (hq : 1 ≤ m → q = pathInteriorPhi (m - 1)) :
    (if 1 ≤ m then Polynomial.C ((-1 : ℝ) * -1) * P * q else 0) =
      P * pathInteriorPhiSigned ((m : ℤ) - 1) := by
  by_cases hm : 1 ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, hq hm,
      show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, pathInteriorPhiSigned_ofNat]; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm, show m = 0 by omega]
    simp [pathInteriorPhiSigned_neg_one]

/-- Exact characteristic polynomial of `(pathGraph n).lapMatrix ℝ + ε • Matrix.single p p 1`
for general vertex `p : Fin n` (`2 ≤ n`) and arbitrary `ε : ℝ`, covering both boundary
(`p = 0` or `p + 1 = n`) and interior centers. -/
theorem charpoly_pathGraph_single_perturb {n : ℕ} (hn : 2 ≤ n) (p : Fin n) (ε : ℝ) :
    ((pathGraph n).lapMatrix ℝ + ε • Matrix.single p p 1).charpoly =
      (Polynomial.X - Polynomial.C (((pathGraph n).degree p : ℝ) + ε)) *
          pathBoundaryPsi p.1 * pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsiNeg ((p.1 : ℤ) - 1) * pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsi p.1 * pathBoundaryPsiNeg ((n : ℤ) - 2 - p.1) := by
  set d0 : ℕ → ℝ := fun k ↦ if k = 0 ∨ k + 1 = n then 1 else 2
  set d : ℕ → ℝ := fun k ↦ d0 k + if k = p.1 then ε else 0
  have hmat : (pathGraph n).lapMatrix ℝ + ε • Matrix.single p p 1 =
      Matrix.tridiag n (fun i ↦ d i.1) (fun _ ↦ -1) (fun _ ↦ -1) := by
    rw [lapMatrix_pathGraph_eq_tridiag hn]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply, tridiag_apply,
      tridiag_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, smul_eq_mul, d, d0]
      by_cases hip : i = p
      · subst hip; simp
      · simp [Ne.symm hip, show i.1 ≠ p.1 from fun h ↦ hip (Fin.ext h)]
    · simp [hij, show ¬ (p = i ∧ p = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
  have hchar :
      (Matrix.tridiag n (fun i : Fin n ↦ d i.1)
        (fun i : Fin (n - 1) ↦ (-1 : ℝ)) (fun i : Fin (n - 1) ↦ (-1 : ℝ))).charpoly =
      seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) n :=
    charpoly_tridiag_eq_seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) n
  rw [hmat]
  change (Matrix.tridiag n (fun i : Fin n ↦ d i.1)
    (fun i : Fin (n - 1) ↦ (-1 : ℝ)) (fun i : Fin (n - 1) ↦ (-1 : ℝ))).charpoly = _
  rw [hchar]
  conv_lhs => rw [show n = p.1 + 1 + (n - 1 - p.1) by omega, seqCharpoly_split]
  have hd_p : d p.1 = ((pathGraph n).degree p : ℝ) + ε := by
    rw [pathGraph_degree_eq hn p]; simp [d, d0]
  have hd_off : ∀ i, i ≠ p.1 → d i = d0 i := fun i h ↦ by simp [d, h]
  have hpref_p : seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) p.1 = pathBoundaryPsi p.1 :=
    seqCharpoly_eq_pathBoundaryPsi fun i hi ↦ by
      rw [hd_off i (by omega)]; simp only [d0]; split_ifs <;> first | rfl | omega
  have hsuf : seqCharpoly (fun k ↦ d (p.1 + 1 + k)) (fun _ ↦ -1) (fun _ ↦ -1) (n - 1 - p.1) =
      pathBoundaryPsi (n - 1 - p.1) :=
    seqCharpoly_eq_pathBoundaryPsi_rev fun k hk ↦ by
      rw [hd_off _ (by omega)]; simp only [d0]; split_ifs <;> first | rfl | omega
  rw [hd_p, hpref_p, hsuf,
    ite_psi_term (fun _ ↦ seqCharpoly_eq_pathBoundaryPsi fun i hi ↦ by
      rw [hd_off i (by omega)]; simp only [d0]; split_ifs <;> first | rfl | omega),
    ite_psi_term_right (fun _ ↦ seqCharpoly_eq_pathBoundaryPsi_rev fun k hk ↦ by
      rw [hd_off _ (by omega)]; simp only [d0]; split_ifs <;> first | rfl | omega),
    show ((n - 1 - p.1 : ℕ) : ℤ) - 1 = (n : ℤ) - 2 - p.1 by omega]

/-- Single-port perturbed path characteristic polynomial at an interior vertex (`0 < p.1` and
`p.1 + 1 < n`), where `(pathGraph n).degree p = 2` and all four boundary minor factors are
nonnegative-indexed. -/
theorem charpoly_pathGraph_single_perturb_interior {n : ℕ} (p : Fin n)
    (hp0 : 0 < p.1) (hpn : p.1 + 1 < n) (ε : ℝ) :
    ((pathGraph n).lapMatrix ℝ + ε • Matrix.single p p 1).charpoly =
      (Polynomial.X - Polynomial.C (2 + ε)) * pathBoundaryPsi p.1 *
          pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsi (p.1 - 1) * pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsi p.1 * pathBoundaryPsi (n - 2 - p.1) := by
  have hn : 2 ≤ n := by omega
  rw [charpoly_pathGraph_single_perturb hn p ε,
    pathGraph_degree_eq hn p, ite_eq_right_iff.mpr fun h ↦ by omega,
    show (p.1 : ℤ) - 1 = ((p.1 - 1 : ℕ) : ℤ) by omega, pathBoundaryPsiNeg_ofNat,
    show (n : ℤ) - 2 - p.1 = ((n - 2 - p.1 : ℕ) : ℤ) by omega, pathBoundaryPsiNeg_ofNat]

/-- Single-port characteristic polynomial stated directly on
`perturbedLaplacian (pathGraph n) ε {p}` for any vertex `p : Fin n` (`2 ≤ n`). -/
theorem charpoly_perturbedLaplacian_pathGraph_single {n : ℕ} (hn : 2 ≤ n) (p : Fin n)
    (ε : ℝ) :
    (perturbedLaplacian (pathGraph n) ε {p}).charpoly =
      (Polynomial.X - Polynomial.C (((pathGraph n).degree p : ℝ) + ε)) *
          pathBoundaryPsi p.1 * pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsiNeg ((p.1 : ℤ) - 1) * pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsi p.1 * pathBoundaryPsiNeg ((n : ℤ) - 2 - p.1) := by
  rw [perturbedLaplacian_def, portProj_singleton]
  exact charpoly_pathGraph_single_perturb hn p ε

/-- Single-port characteristic polynomial stated on `perturbedLaplacian (pathGraph n) ε {p}`
for an interior vertex (`0 < p.1` and `p.1 + 1 < n`). -/
theorem charpoly_perturbedLaplacian_pathGraph_single_interior {n : ℕ} (p : Fin n)
    (hp0 : 0 < p.1) (hpn : p.1 + 1 < n) (ε : ℝ) :
    (perturbedLaplacian (pathGraph n) ε {p}).charpoly =
      (Polynomial.X - Polynomial.C (2 + ε)) * pathBoundaryPsi p.1 *
          pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsi (p.1 - 1) * pathBoundaryPsi (n - 1 - p.1) -
        pathBoundaryPsi p.1 * pathBoundaryPsi (n - 2 - p.1) := by
  rw [perturbedLaplacian_def, portProj_singleton]
  exact charpoly_pathGraph_single_perturb_interior p hp0 hpn ε

/-- Counterexample on `n = 5`, interior vertex `p = 2` (`1`-indexed `p = 3`), and `ε = 1`:
replacing `pathBoundaryPsi` by `paperPsi` fails because `paperPsi 2 = (X - 1)(X - 2)` omits
`- 1`. -/
theorem not_charpoly_pathGraph_single_perturb_paper_psi2 :
    ((pathGraph 5).lapMatrix ℝ +
        (1 : ℝ) • Matrix.single (⟨2, by omega⟩ : Fin 5) (⟨2, by omega⟩ : Fin 5) 1).charpoly ≠
      (Polynomial.X - Polynomial.C (2 + 1)) * paperPsi 2 * paperPsi 2 -
        paperPsi 1 * paperPsi 2 - paperPsi 2 * paperPsi 1 := by
  have hrep := charpoly_pathGraph_single_perturb_interior (n := 5) ⟨2, by omega⟩
    (by norm_num) (by norm_num) (1 : ℝ)
  intro heq; rw [hrep] at heq
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  norm_num [pathBoundaryPsi_two, pathBoundaryPsi_one, paperPsi_two, paperPsi_one] at heval

/-- Boundary counterexample on `n = 3`, `p = 0` (`1`-indexed `p = 1`), and `ε = 1` matching
`proofs.tex` Eq. (11) (`\label{prp:characteristic:path:perturb}`): replacing the endpoint
degree `1` by `2` and `pathBoundaryPsi` by `paperPsiNeg` fails (`-1 ≠ -5` at `s = 0`). -/
theorem not_charpoly_pathGraph_single_perturb_boundary_n3 :
    ((pathGraph 3).lapMatrix ℝ +
        (1 : ℝ) • Matrix.single (⟨0, by omega⟩ : Fin 3) (⟨0, by omega⟩ : Fin 3) 1).charpoly ≠
      (Polynomial.X - Polynomial.C (2 + 1)) * paperPsiNeg 0 * paperPsiNeg 2 -
        paperPsiNeg (-1) * paperPsiNeg 2 - paperPsiNeg 0 * paperPsiNeg 1 := by
  have hrep := charpoly_pathGraph_single_perturb (n := 3) (by omega) ⟨0, by omega⟩ (1 : ℝ)
  intro heq; rw [hrep] at heq
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  have hdeg : ((pathGraph 3).degree ⟨0, by omega⟩ : ℝ) = 1 := by
    rw [pathGraph_degree_eq (by omega)]; simp
  rw [hdeg] at heval
  norm_num [pathBoundaryPsi_two, pathBoundaryPsi_one, pathBoundaryPsiNeg_def,
    paperPsiNeg_def, paperPsi_zero, paperPsi_one, paperPsi_two] at heval

/-- Exact characteristic polynomial of
`(pathGraph n).lapMatrix ℝ + ε • (E_{p₁,p₁} + E_{p₂,p₂})` for separated or adjacent
vertices `p₁ < p₂` in `Fin n` (`2 ≤ n`), expressed uniformly in terms of `pathBoundaryPsi`,
`pathBoundaryPsiNeg`, `pathInteriorPhi`, and `pathInteriorPhiSigned`. -/
theorem charpoly_pathGraph_double_perturb {n : ℕ} (hn : 2 ≤ n)
    (p₁ p₂ : Fin n) (hp : p₁.1 < p₂.1) (ε : ℝ) :
    let m : ℕ := p₂.1 - p₁.1 - 1
    let r₂ : ℕ := n - 1 - p₂.1
    let d₁ : ℝ := ((pathGraph n).degree p₁ : ℝ)
    let d₂ : ℝ := ((pathGraph n).degree p₂ : ℝ)
    ((pathGraph n).lapMatrix ℝ +
        ε • (Matrix.single p₁ p₁ 1 + Matrix.single p₂ p₂ 1)).charpoly =
      (Polynomial.X - Polynomial.C (d₁ + ε)) * (Polynomial.X - Polynomial.C (d₂ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₂ + ε)) *
          pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhi m * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₂ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₁ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₁ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsiNeg ((r₂ : ℤ) - 1) +
        pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhiSigned ((m : ℤ) - 1) *
          pathBoundaryPsi r₂ +
        pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhi m *
          pathBoundaryPsiNeg ((r₂ : ℤ) - 1) +
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 2) * pathBoundaryPsi r₂ +
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) *
          pathBoundaryPsiNeg ((r₂ : ℤ) - 1) := by
  intro m r₂ d₁ d₂
  have hm_def : m = p₂.1 - p₁.1 - 1 := rfl
  have hr₂_def : r₂ = n - 1 - p₂.1 := rfl
  set d0 : ℕ → ℝ := fun k ↦ if k = 0 ∨ k + 1 = n then 1 else 2
  set d : ℕ → ℝ := fun k ↦ d0 k + (if k = p₁.1 then ε else 0) + (if k = p₂.1 then ε else 0)
  have hd_off : ∀ i, i ≠ p₁.1 → i ≠ p₂.1 → d i = d0 i := fun i h1 h2 ↦ by simp [d, h1, h2]
  have hmat : (pathGraph n).lapMatrix ℝ +
      ε • (Matrix.single p₁ p₁ 1 + Matrix.single p₂ p₂ 1) =
      Matrix.tridiag n (fun i ↦ d i.1) (fun _ ↦ -1) (fun _ ↦ -1) := by
    rw [lapMatrix_pathGraph_eq_tridiag hn]
    ext i j
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.single_apply, tridiag_apply, tridiag_apply]
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, smul_eq_mul, d, d0]
      by_cases h1 : i = p₁
      · subst h1
        have h2 : i ≠ p₂ := fun h ↦ by subst h; omega
        simp [Ne.symm h2, show i.1 ≠ p₂.1 from fun h ↦ h2 (Fin.ext h)]
      · have h1v : i.1 ≠ p₁.1 := fun h ↦ h1 (Fin.ext h)
        by_cases h2 : i = p₂
        · subst h2; simp [Ne.symm h1, h1v]
        · simp [Ne.symm h1, Ne.symm h2, h1v, show i.1 ≠ p₂.1 from fun h ↦ h2 (Fin.ext h)]
    · simp [hij, show ¬ (p₁ = i ∧ p₁ = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2),
        show ¬ (p₂ = i ∧ p₂ = j) from fun ⟨h1, h2⟩ ↦ hij (h1.symm.trans h2)]
  have hchar :
      (Matrix.tridiag n (fun i : Fin n ↦ d i.1)
        (fun i : Fin (n - 1) ↦ (-1 : ℝ)) (fun i : Fin (n - 1) ↦ (-1 : ℝ))).charpoly =
      seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) n :=
    charpoly_tridiag_eq_seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) n
  rw [hmat]
  change (Matrix.tridiag n (fun i : Fin n ↦ d i.1)
    (fun i : Fin (n - 1) ↦ (-1 : ℝ)) (fun i : Fin (n - 1) ↦ (-1 : ℝ))).charpoly = _
  rw [hchar]
  conv_lhs => rw [show n = p₂.1 + 1 + r₂ by omega, seqCharpoly_split]
  have hd_p1 : d p₁.1 = d₁ + ε := by
    rw [show d₁ = ((pathGraph n).degree p₁ : ℝ) from rfl, pathGraph_degree_eq hn p₁]
    simp [d, d0, Nat.ne_of_lt hp]
  have hd_p2 : d p₂.1 = d₂ + ε := by
    rw [show d₂ = ((pathGraph n).degree p₂ : ℝ) from rfl, pathGraph_degree_eq hn p₂]
    simp [d, d0, Nat.ne_of_gt hp]
  have hpref_p1 : seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) p₁.1 = pathBoundaryPsi p₁.1 :=
    seqCharpoly_eq_pathBoundaryPsi fun i hi ↦ by
      rw [hd_off i (by omega) (by omega)]; simp only [d0]; split_ifs <;> first | rfl | omega
  have hpref_p1m : 1 ≤ p₁.1 →
      seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) (p₁.1 - 1) = pathBoundaryPsi (p₁.1 - 1) :=
    fun _ ↦ seqCharpoly_eq_pathBoundaryPsi fun i hi ↦ by
      rw [hd_off i (by omega) (by omega)]
      simp only [d0]; split_ifs <;> first | rfl | omega
  have hpref_p2 : seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) p₂.1 =
      (Polynomial.X - Polynomial.C (d₁ + ε)) * pathBoundaryPsi p₁.1 * pathInteriorPhi m -
        pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhi m -
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) := by
    rw [show p₂.1 = p₁.1 + 1 + m by omega, seqCharpoly_split, hd_p1, hpref_p1,
      seqCharpoly_eq_pathInteriorPhi (fun k hk ↦ by
        rw [hd_off _ (by omega) (by omega)]
        simp only [d0]; split_ifs <;> first | rfl | omega),
      ite_psi_term hpref_p1m,
      ite_phi_term_right (fun _ ↦ seqCharpoly_eq_pathInteriorPhi fun k hk ↦ by
        rw [hd_off _ (by omega) (by omega)]
        simp only [d0]; split_ifs <;> first | rfl | omega)]
  have hpref_p2m : seqCharpoly d (fun _ ↦ -1) (fun _ ↦ -1) (p₂.1 - 1) =
      (Polynomial.X - Polynomial.C (d₁ + ε)) * pathBoundaryPsi p₁.1 *
          pathInteriorPhiSigned ((m : ℤ) - 1) -
        pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhiSigned ((m : ℤ) - 1) -
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 2) := by
    by_cases hm0 : m = 0
    · rw [show p₂.1 - 1 = p₁.1 by omega, hpref_p1]
      simp [hm0, pathInteriorPhiSigned_neg_one, pathInteriorPhiSigned_neg_two]
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      rw [show p₂.1 - 1 = p₁.1 + 1 + (m - 1) by omega, seqCharpoly_split, hd_p1, hpref_p1,
        seqCharpoly_eq_pathInteriorPhi (fun k hk ↦ by
          rw [hd_off _ (by omega) (by omega)]
          simp only [d0]; split_ifs <;> first | rfl | omega),
        show (m : ℤ) - 1 = ((m - 1 : ℕ) : ℤ) by omega, pathInteriorPhiSigned_ofNat,
        ite_psi_term hpref_p1m,
        ite_phi_term_right (fun _ ↦ seqCharpoly_eq_pathInteriorPhi fun k hk ↦ by
          rw [hd_off _ (by omega) (by omega)]
          simp only [d0]; split_ifs <;> first | rfl | omega),
        show ((m - 1 : ℕ) : ℤ) - 1 = (m : ℤ) - 2 by omega]
  have hsuf : seqCharpoly (fun k ↦ d (p₂.1 + 1 + k)) (fun _ ↦ -1) (fun _ ↦ -1) r₂ =
      pathBoundaryPsi r₂ :=
    seqCharpoly_eq_pathBoundaryPsi_rev fun k hk ↦ by
      rw [hd_off _ (by omega) (by omega)]
      simp only [d0]; split_ifs <;> first | rfl | omega
  rw [hd_p2, hpref_p2, hsuf, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : 1 ≤ p₂.1) h,
    hpref_p2m,
    ite_psi_term_right (fun _ ↦ seqCharpoly_eq_pathBoundaryPsi_rev fun k hk ↦ by
      rw [hd_off _ (by omega) (by omega)]
      simp only [d0]; split_ifs <;> first | rfl | omega)]
  simp only [map_one, neg_mul, one_mul, neg_neg]; ring

/-- Two-port perturbed path characteristic polynomial specialized to strictly interior
separated centers (`1 ≤ p₁.1`, `p₁.1 + 1 < p₂.1`, `p₂.1 + 1 < n`). -/
theorem charpoly_pathGraph_double_perturb_interior {n : ℕ}
    (p₁ p₂ : Fin n) (hp1 : 1 ≤ p₁.1) (hpsep : p₁.1 + 1 < p₂.1) (hp2 : p₂.1 + 1 < n) (ε : ℝ) :
    let m := p₂.1 - p₁.1 - 1; let r₂ := n - 1 - p₂.1
    ((pathGraph n).lapMatrix ℝ +
        ε • (Matrix.single p₁ p₁ 1 + Matrix.single p₂ p₂ 1)).charpoly =
      (Polynomial.X - Polynomial.C (2 + ε)) ^ 2 *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (2 + ε)) *
          pathBoundaryPsi (p₁.1 - 1) * pathInteriorPhi m * pathBoundaryPsi r₂ -
        2 * (Polynomial.X - Polynomial.C (2 + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi (m - 1) * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (2 + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsi (r₂ - 1) +
        pathBoundaryPsi (p₁.1 - 1) * pathInteriorPhi (m - 1) * pathBoundaryPsi r₂ +
        pathBoundaryPsi (p₁.1 - 1) * pathInteriorPhi m * pathBoundaryPsi (r₂ - 1) +
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 2) * pathBoundaryPsi r₂ +
        pathBoundaryPsi p₁.1 * pathInteriorPhi (m - 1) * pathBoundaryPsi (r₂ - 1) := by
  have hn : 2 ≤ n := by omega
  have hgen := charpoly_pathGraph_double_perturb hn p₁ p₂ (by omega) ε
  dsimp only at hgen ⊢
  rw [hgen, pathGraph_degree_eq hn p₁, ite_eq_right_iff.mpr fun h ↦ by omega,
    pathGraph_degree_eq hn p₂, ite_eq_right_iff.mpr fun h ↦ by omega,
    show (p₁.1 : ℤ) - 1 = ((p₁.1 - 1 : ℕ) : ℤ) by omega, pathBoundaryPsiNeg_ofNat,
    show ((n - 1 - p₂.1 : ℕ) : ℤ) - 1 = ((n - 1 - p₂.1 - 1 : ℕ) : ℤ) by omega,
    pathBoundaryPsiNeg_ofNat,
    show ((p₂.1 - p₁.1 - 1 : ℕ) : ℤ) - 1 = ((p₂.1 - p₁.1 - 1 - 1 : ℕ) : ℤ) by omega,
    pathInteriorPhiSigned_ofNat]; ring

/-- Two-port characteristic polynomial stated directly on
`perturbedLaplacian (pathGraph n) ε {p₁, p₂}` (`2 ≤ n`, `p₁.1 < p₂.1`). -/
theorem charpoly_perturbedLaplacian_pathGraph_double {n : ℕ} (hn : 2 ≤ n)
    (p₁ p₂ : Fin n) (hp : p₁.1 < p₂.1) (ε : ℝ) :
    let m := p₂.1 - p₁.1 - 1; let r₂ := n - 1 - p₂.1
    let d₁ := ((pathGraph n).degree p₁ : ℝ); let d₂ := ((pathGraph n).degree p₂ : ℝ)
    (perturbedLaplacian (pathGraph n) ε {p₁, p₂}).charpoly =
      (Polynomial.X - Polynomial.C (d₁ + ε)) * (Polynomial.X - Polynomial.C (d₂ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₂ + ε)) *
          pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhi m * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₂ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₁ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (d₁ + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsiNeg ((r₂ : ℤ) - 1) +
        pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhiSigned ((m : ℤ) - 1) *
          pathBoundaryPsi r₂ +
        pathBoundaryPsiNeg ((p₁.1 : ℤ) - 1) * pathInteriorPhi m *
          pathBoundaryPsiNeg ((r₂ : ℤ) - 1) +
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 2) * pathBoundaryPsi r₂ +
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) *
          pathBoundaryPsiNeg ((r₂ : ℤ) - 1) := by
  have hne : p₁ ≠ p₂ := fun h ↦ Nat.ne_of_lt hp (congrArg Fin.val h)
  dsimp only; rw [perturbedLaplacian_def, portProj_pair hne]
  exact charpoly_pathGraph_double_perturb hn p₁ p₂ hp ε

/-- Two-port characteristic polynomial on `perturbedLaplacian` for interior separated
centers. -/
theorem charpoly_perturbedLaplacian_pathGraph_double_interior {n : ℕ}
    (p₁ p₂ : Fin n) (hp1 : 1 ≤ p₁.1) (hpsep : p₁.1 + 1 < p₂.1) (hp2 : p₂.1 + 1 < n) (ε : ℝ) :
    let m := p₂.1 - p₁.1 - 1; let r₂ := n - 1 - p₂.1
    (perturbedLaplacian (pathGraph n) ε {p₁, p₂}).charpoly =
      (Polynomial.X - Polynomial.C (2 + ε)) ^ 2 *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (2 + ε)) *
          pathBoundaryPsi (p₁.1 - 1) * pathInteriorPhi m * pathBoundaryPsi r₂ -
        2 * (Polynomial.X - Polynomial.C (2 + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi (m - 1) * pathBoundaryPsi r₂ -
        (Polynomial.X - Polynomial.C (2 + ε)) *
          pathBoundaryPsi p₁.1 * pathInteriorPhi m * pathBoundaryPsi (r₂ - 1) +
        pathBoundaryPsi (p₁.1 - 1) * pathInteriorPhi (m - 1) * pathBoundaryPsi r₂ +
        pathBoundaryPsi (p₁.1 - 1) * pathInteriorPhi m * pathBoundaryPsi (r₂ - 1) +
        pathBoundaryPsi p₁.1 * pathInteriorPhiSigned ((m : ℤ) - 2) * pathBoundaryPsi r₂ +
        pathBoundaryPsi p₁.1 * pathInteriorPhi (m - 1) * pathBoundaryPsi (r₂ - 1) := by
  have hne : p₁ ≠ p₂ := fun h ↦ by have := congrArg Fin.val h; omega
  dsimp only; rw [perturbedLaplacian_def, portProj_pair hne]
  exact charpoly_pathGraph_double_perturb_interior p₁ p₂ hp1 hpsep hp2 ε

/-- Counterexample on `n = 6`, `p₁ = 1`, `p₂ = 4` (`1`-indexed `2`, `5`; `m = 2`, `r₂ = 1`),
and `ε = 1` matching `proofs.tex` Eq. (12) (`\label{prp:characteristic:path:perturb:2}`):
using `paperPsi` instead of `pathInteriorPhi` (with `paperPsi 2` omitting `- 1`) changes
the perturbed characteristic polynomial (`5 ≠ 4` at `s = 0`). -/
theorem not_charpoly_pathGraph_double_perturb_paper :
    ((pathGraph 6).lapMatrix ℝ +
      (1 : ℝ) • (Matrix.single (⟨1, by omega⟩ : Fin 6) (⟨1, by omega⟩ : Fin 6) 1 +
        Matrix.single (⟨4, by omega⟩ : Fin 6) (⟨4, by omega⟩ : Fin 6) 1)).charpoly ≠
      (Polynomial.X - Polynomial.C (2 + 1)) ^ 2 * paperPsi 1 * paperPsi 2 * paperPsi 1 -
        (Polynomial.X - Polynomial.C (2 + 1)) *
          (paperPsi 1 * paperPsi 2 * paperPsi 0 +
           paperPsi 1 * paperPsi 1 * paperPsi 1 +
           paperPsi 0 * paperPsi 2 * paperPsi 1 +
           paperPsi 1 * paperPsi 1 * paperPsi 1) +
        (paperPsi 0 * paperPsi 2 * paperPsi 0 +
         paperPsi 1 * paperPsi 0 * paperPsi 1 +
         paperPsi 1 * paperPsi 1 * paperPsi 0) := by
  have hrep := charpoly_pathGraph_double_perturb_interior (n := 6)
    ⟨1, by omega⟩ ⟨4, by omega⟩ (by norm_num) (by norm_num) (by norm_num) (1 : ℝ)
  intro heq; rw [hrep] at heq
  have heval := congrArg (Polynomial.eval (0 : ℝ)) heq
  simp only [show 4 - 1 - 1 = 2 by omega, show 6 - 1 - 4 = 1 by omega,
    show 1 - 1 = 0 by omega] at heval
  rw [show ((2 : ℕ) : ℤ) - 2 = (0 : ℕ) by rfl, pathInteriorPhiSigned_ofNat] at heval
  norm_num [pathBoundaryPsi_zero, pathBoundaryPsi_one, pathInteriorPhi_zero,
    pathInteriorPhi_one, pathInteriorPhi_add_two, paperPsi_zero, paperPsi_one,
    paperPsi_two] at heval

end PerturbedPath

/-! ### 2. Expansions in `ε` and Low-Degree Perturbation Coefficients -/

section PerturbCoefficients

/-- Linear-in-`ε` perturbation polynomial `b_j(s) = -ψ_j(s) ψ_{n - 1 - j}(s)` for a single
port at `j : Fin n` on `pathGraph n`. -/
noncomputable def pathSinglePerturbB (n : ℕ) (j : Fin n) : ℝ[X] :=
  -(pathBoundaryPsi j.1 * pathBoundaryPsi (n - 1 - j.1))

/-- Definitional unfolding of `pathSinglePerturbB`. -/
theorem pathSinglePerturbB_def (n : ℕ) (j : Fin n) :
    pathSinglePerturbB n j = -(pathBoundaryPsi j.1 * pathBoundaryPsi (n - 1 - j.1)) := by rfl

/-- Exact `ε`-expansion of `(perturbedLaplacian (pathGraph n) ε {j}).charpoly` (`2 ≤ n`). -/
theorem charpoly_perturbedLaplacian_pathGraph_singleton {n : ℕ} (hn : 2 ≤ n) (j : Fin n)
    (ε : ℝ) :
    (perturbedLaplacian (pathGraph n) ε {j}).charpoly =
      ((pathGraph n).lapMatrix ℝ).charpoly + Polynomial.C ε * pathSinglePerturbB n j := by
  have hε := charpoly_perturbedLaplacian_pathGraph_single hn j ε
  have h0 := charpoly_perturbedLaplacian_pathGraph_single hn j 0
  have hzero : perturbedLaplacian (pathGraph n) 0 {j} = (pathGraph n).lapMatrix ℝ := by
    simp [perturbedLaplacian_def]
  rw [hzero, add_zero] at h0; rw [hε, map_add, pathSinglePerturbB_def]; linear_combination -h0

/-- Constant term of `pathSinglePerturbB n j` (`2 ≤ n`): `(-1)^n` (`= -1` for odd `n`). -/
theorem pathSinglePerturbB_coeff_zero {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (pathSinglePerturbB n j).coeff 0 = (-1 : ℝ) ^ n := by
  rw [pathSinglePerturbB_def, Polynomial.coeff_neg, Polynomial.mul_coeff_zero,
    pathBoundaryPsi_coeff_zero, pathBoundaryPsi_coeff_zero, ← pow_add,
    show j.1 + (n - 1 - j.1) = n - 1 by omega]
  conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
  ring

private lemma coeff_mul_one {R : Type*} [Semiring R] (p q : R[X]) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp

/-- Linear coefficient of `pathSinglePerturbB n j` (`2 ≤ n`). -/
theorem pathSinglePerturbB_coeff_one {n : ℕ} (hn : 2 ≤ n) (j : Fin n) :
    (pathSinglePerturbB n j).coeff 1 = (-1 : ℝ) ^ (n - 1) *
      ((((n : ℝ) - 1) ^ 2 + 2 * ((n : ℝ) - 1)) / 4 +
        (((j.1 : ℝ) + 1) - ((n : ℝ) + 1) / 2) ^ 2) := by
  rw [pathSinglePerturbB_def, Polynomial.coeff_neg, coeff_mul_one,
    pathBoundaryPsi_coeff_zero, pathBoundaryPsi_coeff_one,
    pathBoundaryPsi_coeff_one, pathBoundaryPsi_coeff_zero]
  have hexp1 : (-1 : ℝ) ^ j.1 * ((-1 : ℝ) ^ (n - 1 - j.1 + 1) *
      (((n - 1 - j.1 : ℕ) : ℝ) * (((n - 1 - j.1 : ℕ) : ℝ) + 1) / 2)) =
      (-1 : ℝ) ^ n * (((n - 1 - j.1 : ℕ) : ℝ) * (((n - 1 - j.1 : ℕ) : ℝ) + 1) / 2) := by
    rw [← mul_assoc, ← pow_add, show j.1 + (n - 1 - j.1 + 1) = n by omega]
  have hexp2 : (-1 : ℝ) ^ (j.1 + 1) * ((j.1 : ℝ) * ((j.1 : ℝ) + 1) / 2) *
      (-1 : ℝ) ^ (n - 1 - j.1) = (-1 : ℝ) ^ n * ((j.1 : ℝ) * ((j.1 : ℝ) + 1) / 2) := by
    rw [mul_right_comm, ← pow_add, show j.1 + 1 + (n - 1 - j.1) = n by omega]
  have hcast : ((n - 1 - j.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (j.1 : ℝ) := by
    rw [Nat.cast_sub (by omega : j.1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hsign : -((-1 : ℝ) ^ n) = (-1 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  rw [hexp1, hexp2, hcast, ← hsign]; ring

/-- For odd `n ≥ 3`, exact `ε`-expansion and constant/linear coefficients of
`pathSinglePerturbB n j`. -/
theorem charpoly_perturbedLaplacian_pathGraph_singleton_odd {n : ℕ}
    (hn_odd : Odd n) (hn : 3 ≤ n) (j : Fin n) (ε : ℝ) :
    let pstar : ℝ := ((n : ℝ) + 1) / 2
    (perturbedLaplacian (pathGraph n) ε {j}).charpoly =
        ((pathGraph n).lapMatrix ℝ).charpoly + Polynomial.C ε * pathSinglePerturbB n j ∧
      (pathSinglePerturbB n j).coeff 0 = -1 ∧
      (pathSinglePerturbB n j).coeff 1 =
        (((n : ℝ) - 1) ^ 2 + 2 * ((n : ℝ) - 1)) / 4 + (((j.1 : ℝ) + 1) - pstar) ^ 2 := by
  have hn2 : 2 ≤ n := by omega
  refine ⟨charpoly_perturbedLaplacian_pathGraph_singleton hn2 j ε,
    by rw [pathSinglePerturbB_coeff_zero hn2 j, Odd.neg_one_pow hn_odd], ?_⟩
  rcases hn_odd with ⟨k, rfl⟩
  rw [pathSinglePerturbB_coeff_one hn2 j, Even.neg_one_pow ⟨k, by omega⟩, one_mul]

/-- Counterexample on `P_3` (`n = 3`, `j = 1`, `ε = 1`) showing that `perturbedLaplacianNeg`
(`L_n - ε e_j e_j^T`) does not have characteristic polynomial `a(s) + ε b_j(s)`. -/
theorem not_charpoly_eq_of_opposite_eps_sign :
    (perturbedLaplacianNeg (pathGraph 3) 1 {⟨1, by omega⟩}).charpoly ≠
      ((pathGraph 3).lapMatrix ℝ).charpoly +
        Polynomial.C 1 * pathSinglePerturbB 3 ⟨1, by omega⟩ := by
  rw [perturbedLaplacianNeg_eq_perturbedLaplacian,
    charpoly_perturbedLaplacian_pathGraph_singleton (by omega)]
  intro heq
  have hc0 := congrArg (fun p : ℝ[X] ↦ p.coeff 0) heq
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul,
    pathSinglePerturbB_coeff_zero (by omega : 2 ≤ 3)] at hc0
  norm_num at hc0

/-- Linear-in-`ε` perturbation polynomial `b_{j₁, j₂}(s) = b_{j₁}(s) + b_{j₂}(s)` for two
ports on `pathGraph n`. -/
noncomputable def pathDoublePerturbB (n : ℕ) (j₁ j₂ : Fin n) : ℝ[X] :=
  pathSinglePerturbB n j₁ + pathSinglePerturbB n j₂

/-- Definitional unfolding of `pathDoublePerturbB`. -/
theorem pathDoublePerturbB_def (n : ℕ) (j₁ j₂ : Fin n) :
    pathDoublePerturbB n j₁ j₂ = pathSinglePerturbB n j₁ + pathSinglePerturbB n j₂ := by rfl

/-- Quadratic-in-`ε` perturbation polynomial
`c_{j₁, j₂}(s) = ψ_{j₁}(s) φ_{j₂ - j₁ - 1}(s) ψ_{n - 1 - j₂}(s)` for two ports `j₁ < j₂` on
`pathGraph n`. -/
noncomputable def pathDoublePerturbC (n : ℕ) (j₁ j₂ : Fin n) : ℝ[X] :=
  pathBoundaryPsi j₁.1 * pathInteriorPhi (j₂.1 - j₁.1 - 1) * pathBoundaryPsi (n - 1 - j₂.1)

/-- Definitional unfolding of `pathDoublePerturbC`. -/
theorem pathDoublePerturbC_def (n : ℕ) (j₁ j₂ : Fin n) :
    pathDoublePerturbC n j₁ j₂ =
      pathBoundaryPsi j₁.1 * pathInteriorPhi (j₂.1 - j₁.1 - 1) *
        pathBoundaryPsi (n - 1 - j₂.1) := by rfl

/-- Physical center vertex `(n - 2) / 4` (`1`-indexed `(n + 2) / 4`) of the left half of
`pathGraph n` when `n ≡ 2 (mod 4)`. -/
def pathDoubleOptCenterLeft (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨(n - 2) / 4, by omega⟩

/-- Underlying index of `pathDoubleOptCenterLeft`. -/
@[simp] theorem pathDoubleOptCenterLeft_val (n : ℕ) (hn : 2 ≤ n) :
    (pathDoubleOptCenterLeft n hn).1 = (n - 2) / 4 := by rfl

/-- Physical center vertex `(3n - 2) / 4` (`1`-indexed `(3n + 2) / 4`) of the right half of
`pathGraph n` when `n ≡ 2 (mod 4)`. -/
def pathDoubleOptCenterRight (n : ℕ) (hn : 2 ≤ n) : Fin n := ⟨(3 * n - 2) / 4, by omega⟩

/-- Underlying index of `pathDoubleOptCenterRight`. -/
@[simp] theorem pathDoubleOptCenterRight_val (n : ℕ) (hn : 2 ≤ n) :
    (pathDoubleOptCenterRight n hn).1 = (3 * n - 2) / 4 := by rfl

private lemma charmatrix_add_smul_single {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (u : ℝ) :
    (A + u • Matrix.single j j 1).charmatrix = A.charmatrix.updateRow j
      (A.charmatrix j +
        Polynomial.C u • fun k : Fin n ↦ if k = j then (-1 : ℝ[X]) else 0) := by
  refine Matrix.ext fun i k ↦ ?_
  by_cases hij : i = j
  · subst hij; simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hki : k = i
    · subst hki; simp only [Matrix.charmatrix_apply_eq, Matrix.add_apply, Matrix.smul_apply,
        Matrix.single_apply, and_self, ↓reduceIte, smul_eq_mul, mul_one, map_add]; ring
    · have hik : i ≠ k := fun h ↦ hki h.symm
      rw [Matrix.charmatrix_apply_ne _ _ _ hik, Matrix.charmatrix_apply_ne _ _ _ hik,
        Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]; simp [hik, hki]
  · rw [Matrix.updateRow_ne hij]
    by_cases hik : i = k
    · subst hik; rw [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_eq,
        Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]; simp [Ne.symm hij]
    · rw [Matrix.charmatrix_apply_ne _ _ _ hik, Matrix.charmatrix_apply_ne _ _ _ hik,
        Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply]; simp [Ne.symm hij]

private lemma charpoly_add_smul_single_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (j : Fin n) (u : ℝ) : (A + u • Matrix.single j j 1).charpoly =
      A.charpoly + Polynomial.C u *
        (A.charmatrix.updateRow j (fun k ↦ if k = j then (-1 : ℝ[X]) else 0)).det := by
  rw [Matrix.charpoly, charmatrix_add_smul_single, Matrix.det_updateRow_add,
    Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, ← Matrix.charpoly]

private lemma charpoly_add_smul_pair_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) (ε : ℝ) :
    let v₁ : Fin n → ℝ[X] := fun k ↦ if k = j₁ then -1 else 0
    let v₂ : Fin n → ℝ[X] := fun k ↦ if k = j₂ then -1 else 0
    (A + ε • (Matrix.single j₁ j₁ 1 + Matrix.single j₂ j₂ 1)).charpoly =
      A.charpoly + Polynomial.C ε * ((A.charmatrix.updateRow j₁ v₁).det +
        (A.charmatrix.updateRow j₂ v₂).det) +
        Polynomial.C (ε ^ 2) * ((A.charmatrix.updateRow j₂ v₂).updateRow j₁ v₁).det := by
  intro v₁ v₂
  rw [smul_add, ← add_assoc, charpoly_add_smul_single_eq (A + ε • Matrix.single j₁ j₁ 1) j₂ ε,
    charpoly_add_smul_single_eq A j₁ ε, charmatrix_add_smul_single A j₁ ε,
    Matrix.updateRow_comm _ hne,
    show A.charmatrix j₁ = (A.charmatrix.updateRow j₂ v₂) j₁ from
      (Matrix.updateRow_ne hne).symm,
    Matrix.det_updateRow_add, Matrix.updateRow_eq_self, Matrix.det_updateRow_smul, sq,
    map_mul]
  ring

/-- Exact `ε`-expansion of `(perturbedLaplacian (pathGraph n) ε {j₁, j₂}).charpoly`
for `2 ≤ n` and `j₁.1 < j₂.1`:
`det(sI - \tilde{\tilde{L}}_n) = a(s) + ε b_{j₁,j₂}(s) + ε^2 c_{j₁,j₂}(s)`. -/
theorem charpoly_perturbedLaplacian_pathGraph_pair {n : ℕ} (hn : 2 ≤ n)
    (j₁ j₂ : Fin n) (hj : j₁.1 < j₂.1) (ε : ℝ) :
    (perturbedLaplacian (pathGraph n) ε {j₁, j₂}).charpoly =
      ((pathGraph n).lapMatrix ℝ).charpoly + Polynomial.C ε * pathDoublePerturbB n j₁ j₂ +
        Polynomial.C (ε ^ 2) * pathDoublePerturbC n j₁ j₂ := by
  have hne : j₁ ≠ j₂ := fun h ↦ Nat.ne_of_lt hj (congrArg Fin.val h)
  set A := (pathGraph n).lapMatrix ℝ
  set v₁ : Fin n → ℝ[X] := fun k ↦ if k = j₁ then -1 else 0
  set v₂ : Fin n → ℝ[X] := fun k ↦ if k = j₂ then -1 else 0
  set R₁₂ : ℝ[X] := ((A.charmatrix.updateRow j₂ v₂).updateRow j₁ v₁).det
  have hdet : ∀ j : Fin n,
      (A.charmatrix.updateRow j (fun k ↦ if k = j then (-1 : ℝ[X]) else 0)).det =
        pathSinglePerturbB n j := fun j ↦ by
    have h1 := charpoly_add_smul_single_eq A j 1
    have h2 := charpoly_perturbedLaplacian_pathGraph_singleton hn j 1
    rw [perturbedLaplacian_def, portProj_singleton] at h2
    simp only [map_one, one_mul] at h1 h2; exact add_left_cancel (h1.symm.trans h2)
  have hquad : ∀ t : ℝ, (A + t • (Matrix.single j₁ j₁ 1 + Matrix.single j₂ j₂ 1)).charpoly =
      A.charpoly + Polynomial.C t * pathDoublePerturbB n j₁ j₂ +
        Polynomial.C (t ^ 2) * R₁₂ := by
    intro t; have h := charpoly_add_smul_pair_eq A hne t; dsimp only at h
    rw [h, hdet j₁, hdet j₂, pathDoublePerturbB_def]
  set m := j₂.1 - j₁.1 - 1; set r₂ := n - 1 - j₂.1
  set d₁ := ((pathGraph n).degree j₁ : ℝ); set d₂ := ((pathGraph n).degree j₂ : ℝ)
  set Q₁ : ℝ[X] := -((Polynomial.X - Polynomial.C d₁) + (Polynomial.X - Polynomial.C d₂)) *
      pathBoundaryPsi j₁.1 * pathInteriorPhi m * pathBoundaryPsi r₂ +
    pathBoundaryPsiNeg ((j₁.1 : ℤ) - 1) * pathInteriorPhi m * pathBoundaryPsi r₂ +
    2 * pathBoundaryPsi j₁.1 * pathInteriorPhiSigned ((m : ℤ) - 1) * pathBoundaryPsi r₂ +
    pathBoundaryPsi j₁.1 * pathInteriorPhi m * pathBoundaryPsiNeg ((r₂ : ℤ) - 1)
  have hprop : ∀ t : ℝ, (A + t • (Matrix.single j₁ j₁ 1 + Matrix.single j₂ j₂ 1)).charpoly =
      (A + (0 : ℝ) • (Matrix.single j₁ j₁ 1 + Matrix.single j₂ j₂ 1)).charpoly +
        Polynomial.C t * Q₁ + Polynomial.C (t ^ 2) * pathDoublePerturbC n j₁ j₂ := fun t ↦ by
    have ht := charpoly_pathGraph_double_perturb hn j₁ j₂ hj t
    have h0 := charpoly_pathGraph_double_perturb hn j₁ j₂ hj 0
    dsimp only at ht h0; rw [add_zero, add_zero] at h0
    rw [ht, h0, map_add, map_add, sq, map_mul, pathDoublePerturbC_def]
    dsimp only [Q₁, m, r₂, d₁, d₂]; ring
  have hR₁₂ : R₁₂ = pathDoublePerturbC n j₁ j₂ := by
    have heq : ∀ t : ℝ,
        A.charpoly + Polynomial.C t * pathDoublePerturbB n j₁ j₂ +
            Polynomial.C (t ^ 2) * R₁₂ =
          A.charpoly + Polynomial.C t * Q₁ +
            Polynomial.C (t ^ 2) * pathDoublePerturbC n j₁ j₂ :=
      fun t ↦ by simpa using (hquad t).symm.trans (hprop t)
    have h1 := heq 1; have hm1 := heq (-1)
    simp only [map_one, one_mul, one_pow, map_neg, neg_mul, even_two.neg_one_pow] at h1 hm1
    have h2 : (2 : ℝ[X]) * R₁₂ = (2 : ℝ[X]) * pathDoublePerturbC n j₁ j₂ := by
      linear_combination h1 + hm1
    have hhalf : Polynomial.C (1 / 2 : ℝ) * (2 : ℝ[X]) = 1 := by
      rw [show (2 : ℝ[X]) = Polynomial.C 2 from rfl, ← map_mul]; norm_num
    calc R₁₂ = Polynomial.C (1 / 2 : ℝ) * ((2 : ℝ[X]) * R₁₂) := by
          rw [← mul_assoc, hhalf, one_mul]
      _ = Polynomial.C (1 / 2 : ℝ) * ((2 : ℝ[X]) * pathDoublePerturbC n j₁ j₂) := by rw [h2]
      _ = pathDoublePerturbC n j₁ j₂ := by rw [← mul_assoc, hhalf, one_mul]
  rw [perturbedLaplacian_def, portProj_pair hne, hquad ε, hR₁₂]

/-- Constant term of `pathDoublePerturbB n j₁ j₂` (`2 ≤ n`): `2 * (-1)^n`. -/
theorem pathDoublePerturbB_coeff_zero {n : ℕ} (hn : 2 ≤ n) (j₁ j₂ : Fin n) :
    (pathDoublePerturbB n j₁ j₂).coeff 0 = 2 * (-1 : ℝ) ^ n := by
  rw [pathDoublePerturbB_def, Polynomial.coeff_add, pathSinglePerturbB_coeff_zero hn,
    pathSinglePerturbB_coeff_zero hn]; ring

/-- Linear coefficient of `pathDoublePerturbB n j₁ j₂` (`2 ≤ n`). -/
theorem pathDoublePerturbB_coeff_one {n : ℕ} (hn : 2 ≤ n) (j₁ j₂ : Fin n) :
    (pathDoublePerturbB n j₁ j₂).coeff 1 = (-1 : ℝ) ^ (n - 1) *
      ((3 * (n : ℝ) ^ 2 - 4) / 8 - (n : ℝ) * (((j₁.1 : ℝ) + 1) - ((j₂.1 : ℝ) + 1)) / 2 +
        (((j₁.1 : ℝ) + 1) - ((n : ℝ) + 2) / 4) ^ 2 +
        (((j₂.1 : ℝ) + 1) - (3 * (n : ℝ) + 2) / 4) ^ 2) := by
  rw [pathDoublePerturbB_def, Polynomial.coeff_add, pathSinglePerturbB_coeff_one hn,
    pathSinglePerturbB_coeff_one hn]; ring

/-- Constant term of `pathDoublePerturbC n j₁ j₂` (`2 ≤ n`, `j₁.1 < j₂.1`). -/
theorem pathDoublePerturbC_coeff_zero {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : Fin n}
    (hj : j₁.1 < j₂.1) :
    (pathDoublePerturbC n j₁ j₂).coeff 0 =
      (-1 : ℝ) ^ (n - 2) * (((j₂.1 : ℝ) + 1) - ((j₁.1 : ℝ) + 1)) := by
  rw [pathDoublePerturbC_def, Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero,
    pathBoundaryPsi_coeff_zero, pathInteriorPhi_coeff_zero, pathBoundaryPsi_coeff_zero]
  have hcast : ((j₂.1 - j₁.1 - 1 : ℕ) : ℝ) + 1 = ((j₂.1 : ℝ) + 1) - ((j₁.1 : ℝ) + 1) := by
    rw [Nat.cast_sub (by omega : 1 ≤ j₂.1 - j₁.1), Nat.cast_sub (by omega : j₁.1 ≤ j₂.1),
      Nat.cast_one]; ring
  rw [hcast]
  calc (-1 : ℝ) ^ j₁.1 *
          ((-1 : ℝ) ^ (j₂.1 - j₁.1 - 1) * (((j₂.1 : ℝ) + 1) - ((j₁.1 : ℝ) + 1))) *
        (-1 : ℝ) ^ (n - 1 - j₂.1) =
        ((-1 : ℝ) ^ j₁.1 * (-1 : ℝ) ^ (j₂.1 - j₁.1 - 1) * (-1 : ℝ) ^ (n - 1 - j₂.1)) *
          (((j₂.1 : ℝ) + 1) - ((j₁.1 : ℝ) + 1)) := by ring
    _ = (-1 : ℝ) ^ (n - 2) * (((j₂.1 : ℝ) + 1) - ((j₁.1 : ℝ) + 1)) := by
        rw [← pow_add, ← pow_add,
          show j₁.1 + (j₂.1 - j₁.1 - 1) + (n - 1 - j₂.1) = n - 2 by omega]

/-- For even `n ≥ 6` with `n / 2` odd and ports separated across `n / 2`, half-center
locations and exact `ε`-polynomial coefficients of
`(perturbedLaplacian (pathGraph n) ε {j₁, j₂}).charpoly`. -/
theorem charpoly_perturbedLaplacian_pathGraph_pair_even {n : ℕ}
    (hn_even : Even n) (hn_half : Odd (n / 2)) (hn : 6 ≤ n)
    (j₁ j₂ : Fin n) (hj₁ : j₁.1 + 1 < n / 2) (hj₂ : n / 2 < j₂.1 + 1) (ε : ℝ) :
    let hn2 : 2 ≤ n := by omega
    let p₁star : Fin n := pathDoubleOptCenterLeft n hn2
    let p₂star : Fin n := pathDoubleOptCenterRight n hn2
    ((p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 ∧ (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4 ∧
      p₁star.1 + 1 < n / 2 ∧ n / 2 < p₂star.1 + 1) ∧
    (perturbedLaplacian (pathGraph n) ε {j₁, j₂}).charpoly =
        ((pathGraph n).lapMatrix ℝ).charpoly + Polynomial.C ε * pathDoublePerturbB n j₁ j₂ +
          Polynomial.C (ε ^ 2) * pathDoublePerturbC n j₁ j₂ ∧
      (pathDoublePerturbB n j₁ j₂).coeff 0 = 2 ∧
      (pathDoublePerturbB n j₁ j₂).coeff 1 = -((3 * (n : ℝ) ^ 2 - 4) / 8 -
        (n : ℝ) * (((j₁.1 : ℝ) + 1) - ((j₂.1 : ℝ) + 1)) / 2 +
        (((j₁.1 : ℝ) + 1) - ((p₁star.1 : ℝ) + 1)) ^ 2 +
        (((j₂.1 : ℝ) + 1) - ((p₂star.1 : ℝ) + 1)) ^ 2) ∧
      (pathDoublePerturbC n j₁ j₂).coeff 0 = ((j₂.1 : ℝ) + 1) - ((j₁.1 : ℝ) + 1) := by
  intro hn2 p₁star p₂star
  have hn_mod : ∃ k : ℕ, n = 4 * k + 2 := by
    rcases hn_even with ⟨m, hm⟩; have hm_eq : n / 2 = m := by omega
    rw [hm_eq] at hn_half; rcases hn_half with ⟨k, rfl⟩; exact ⟨k, by omega⟩
  rcases hn_mod with ⟨k, hk⟩
  have hp₁_val : p₁star.1 = k := by simp only [p₁star, pathDoubleOptCenterLeft_val, hk]; omega
  have hp₂_val : p₂star.1 = 3 * k + 1 := by
    simp only [p₂star, pathDoubleOptCenterRight_val, hk]; omega
  have hp₁_real : (p₁star.1 : ℝ) + 1 = ((n : ℝ) + 2) / 4 := by
    rw [hp₁_val, hk]; push_cast; ring
  have hp₂_real : (p₂star.1 : ℝ) + 1 = (3 * (n : ℝ) + 2) / 4 := by
    rw [hp₂_val, hk]; push_cast; ring
  have hj_lt : j₁.1 < j₂.1 := by omega
  refine ⟨⟨hp₁_real, hp₂_real, by omega, by omega⟩,
    charpoly_perturbedLaplacian_pathGraph_pair hn2 j₁ j₂ hj_lt ε, ?_, ?_, ?_⟩
  · rw [pathDoublePerturbB_coeff_zero hn2 j₁ j₂, Even.neg_one_pow hn_even, mul_one]
  · rw [pathDoublePerturbB_coeff_one hn2 j₁ j₂, Odd.neg_one_pow ⟨2 * k, by omega⟩,
      hp₁_real, hp₂_real]; ring
  · rw [pathDoublePerturbC_coeff_zero hn2 hj_lt, Even.neg_one_pow ⟨2 * k, by omega⟩, one_mul]

end PerturbCoefficients

end Papers.arxiv_2406_05512
