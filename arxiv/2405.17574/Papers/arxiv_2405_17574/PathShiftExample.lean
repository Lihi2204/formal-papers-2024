module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mayara Antunes, Bernardo Carvalho,
   Welington Cordeiro, José Cueto, "Gluing-orbit property, local stable/unstable sets, and
   induced dynamics on hyperspace", arXiv:2405.17574, https://arxiv.org/abs/2405.17574. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.HyperbolicMarkovCoding.MarkovShift
public import PaperLib.Dynamics.SymbolicDynamics.MarkovTrace
public import Papers.arxiv_2405_17574.HyperspaceGluing

/-!
# Bidirectional 4-Vertex Path Shift: Gluing-Orbit Without Topological Mixing

This module formalizes the classical counterexample of a transitive two-sided shift of finite type
on four vertices $1 \leftrightarrow 2 \leftrightarrow 3 \leftrightarrow 4$ (`Fin 4`) that satisfies
two-sided shadowing and the Bomfim–Varandas gluing-orbit property, has matrix period $2$ and fails
topological mixing, and therefore has an induced hyperspace map $2^\sigma$ failing the gluing-orbit
property:

1. **Adjacency matrix and powers**:
   Defines the $4 \times 4$ adjacency matrix `Dynamics.pathFourMatrix` via `Matrix.of`, its induced
   transition relation `Dynamics.PathFourRel` with `DecidableRel` and `{0, 1}`-transition matrix
   bridges, and the exact closed-form squares and cubes `Dynamics.pathFourMatrixSq` and
   `Dynamics.pathFourMatrixCube`.
2. **Irreducibility, bipartite parity, and period $2$**:
   Proves `Dynamics.isIrreducibleNat_pathFourMatrix` and
   `Dynamics.isIrreducible_transitionMatrix_pathFourRel` from $M, M^2, M^3$; proves bipartite walk
   parity `Dynamics.even_add_of_pathFourMatrix_pow_pos` and diagonal return characterization
   `Dynamics.pathFourMatrix_pow_diag_pos_iff_even`; defines the `ℕ∞`-valued state and matrix
   periods `Dynamics.matrixStatePeriod` and `Dynamics.matrixPeriod` (taking `⊤` when no
   positive-length self-return or finite state period exists, with `= ⊤` and `= (p : ℕ∞)`
   characterizations); and proves `Dynamics.matrixStatePeriod_pathFourMatrix`,
   `Dynamics.matrixPeriod_pathFourMatrix`, and `Dynamics.not_isPrimitiveNat_pathFourMatrix`.
3. **Shift dynamics and hyperspace obstruction**:
   Establishes the carrier bridge to
   `SymbolicDynamics.FullShift.twoSidedMarkovShift pathFourMatrix`,
   infinitude `Dynamics.instInfinitePathFourSpace` of `Dynamics.TwoSidedMarkovSpace PathFourRel`,
   two-sided shadowing (`Dynamics.hasTwoSidedShadowing_pathFourShift`), topological transitivity
   (`Dynamics.isTopologicallyTransitive_pathFourShift`), base gluing-orbit
   (`Dynamics.hasGluingOrbit_pathFourShift`), failure of topological mixing
   (`Dynamics.not_isTopologicallyMixing_pathFourShift`), and failure of hyperspace gluing-orbit
   (`Dynamics.not_hasGluingOrbit_nonemptyCompactsMap_pathFourShift`), bundled in
   `Dynamics.pathFourShift_summary`.

## Main declarations

- `Dynamics.pathFourMatrix`, `Dynamics.PathFourRel`, `Dynamics.isZeroOne_pathFourMatrix`,
  `Dynamics.transitionMatrix_nat_pathFourRel`, `Dynamics.pathFourMatrixSq`,
  `Dynamics.pathFourMatrix_pow_two`, `Dynamics.pathFourMatrixCube`,
  `Dynamics.pathFourMatrix_pow_three`: adjacency matrix, relation, and exact powers $M^2, M^3$.
- `Dynamics.isIrreducibleNat_pathFourMatrix`, `Dynamics.isIrreducible_transitionMatrix_pathFourRel`,
  `Dynamics.even_add_of_pathFourMatrix_pow_pos`, `Dynamics.pathFourMatrix_pow_diag_pos_iff_even`:
  irreducibility and bipartite diagonal return parity.
- `Dynamics.matrixStatePeriod`, `Dynamics.matrixStatePeriod_eq_top_iff`,
  `Dynamics.matrixStatePeriod_eq_natCast_iff`, `Dynamics.matrixPeriod`,
  `Dynamics.matrixPeriod_eq_top_iff`, `Dynamics.matrixPeriod_eq_natCast_iff`,
  `Dynamics.matrixStatePeriod_pathFourMatrix`, `Dynamics.matrixPeriod_pathFourMatrix`,
  `Dynamics.not_isPrimitiveNat_pathFourMatrix`,
  `Dynamics.not_isPrimitive_transitionMatrix_pathFourRel`: `ℕ∞`-valued state and matrix period API,
  period $2$ for `Dynamics.pathFourMatrix`, and failure of primitivity.
- `Dynamics.twoSidedMarkovSet_pathFourRel_eq`, `Dynamics.instInfinitePathFourSpace`,
  `Dynamics.hasTwoSidedShadowing_pathFourShift`, `Dynamics.isTopologicallyTransitive_pathFourShift`,
  `Dynamics.hasGluingOrbit_pathFourShift`, `Dynamics.not_isTopologicallyMixing_pathFourShift`,
  `Dynamics.not_hasGluingOrbit_nonemptyCompactsMap_pathFourShift`, `Dynamics.pathFourShift_summary`:
  dynamical properties of $\sigma : \Omega_M \simeq_t \Omega_M$ and hyperspace failure for
  $2^\sigma$.

## Source correspondence

Corresponds to `subm_arxiv.tex`:
- Example 3.4: all declarations in this module, modeling the bidirectional
  path graph $1 \leftrightarrow 2 \leftrightarrow 3 \leftrightarrow 4$ on `Fin 4` and its two-sided
  Markov shift `Dynamics.twoSidedMarkovShift Papers.arxiv_2405_17574.PathFourRel`.
-/

@[expose] public section

namespace Papers.arxiv_2405_17574

open Dynamics Function Set TopologicalSpace

/-! ### 1. The $4 \times 4$ path adjacency matrix, transition relation, and powers -/

section PathFourMatrix

/-- The $4 \times 4$ adjacency matrix of the bidirectional path graph on `Fin 4`
($0 \leftrightarrow 1 \leftrightarrow 2 \leftrightarrow 3$). -/
def pathFourMatrix : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0

/-- Definitional unfolding of `Dynamics.pathFourMatrix`. -/
lemma pathFourMatrix_def :
    pathFourMatrix = Matrix.of fun i j : Fin 4 ↦ if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `Dynamics.pathFourMatrix`. -/
@[simp, grind =]
lemma pathFourMatrix_apply (i j : Fin 4) :
    pathFourMatrix i j = if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then 1 else 0 := rfl

/-- Symmetry of `Dynamics.pathFourMatrix`. -/
theorem pathFourMatrix_comm (i j : Fin 4) : pathFourMatrix i j = pathFourMatrix j i := by
  simp only [pathFourMatrix_apply, or_comm]

/-- `Dynamics.pathFourMatrix` is a `{0, 1}`-matrix. -/
theorem isZeroOne_pathFourMatrix : pathFourMatrix.IsZeroOne := fun i j ↦ by
  simp only [pathFourMatrix_apply]
  split_ifs <;> simp

/-- Transition relation on `Fin 4` induced by `Dynamics.pathFourMatrix` (`M i j = 1`). -/
def PathFourRel (i j : Fin 4) : Prop := pathFourMatrix i j = 1

/-- Definitional unfolding of `Dynamics.PathFourRel`. -/
lemma pathFourRel_def (i j : Fin 4) : PathFourRel i j = (pathFourMatrix i j = 1) := rfl

/-- Characterization of `Dynamics.PathFourRel` via entries of `Dynamics.pathFourMatrix`. -/
@[simp, grind =]
lemma pathFourRel_iff {i j : Fin 4} : PathFourRel i j ↔ pathFourMatrix i j = 1 := Iff.rfl

/-- Characterization of `Dynamics.PathFourRel` via unit-distance adjacency on `Fin 4`. -/
lemma pathFourRel_iff_adj {i j : Fin 4} : PathFourRel i j ↔ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 := by
  rw [pathFourRel_iff, pathFourMatrix_apply]
  split_ifs with h <;> simp [h]

/-- Decidability of `Dynamics.PathFourRel`. -/
instance instDecidableRelPathFourRel : DecidableRel PathFourRel := fun i j ↦
  inferInstanceAs (Decidable (pathFourMatrix i j = 1))

/-- The `ℕ`-valued indicator transition matrix of `Dynamics.PathFourRel` equals
`Dynamics.pathFourMatrix`. -/
@[simp]
theorem transitionMatrix_nat_pathFourRel :
    Matrix.transitionMatrix ℕ PathFourRel = pathFourMatrix := by
  ext i j
  by_cases h : PathFourRel i j
  · rw [Matrix.transitionMatrix_apply_of ℕ h, pathFourRel_iff.mp h]
  · rw [Matrix.transitionMatrix_apply_of_not ℕ h]
    rcases isZeroOne_pathFourMatrix i j with h0 | h1
    · exact h0.symm
    · exact False.elim (h (pathFourRel_iff.mpr h1))

/-- The `ℝ`-valued indicator transition matrix of `Dynamics.PathFourRel` equals the `Nat.cast`
entrywise image of `Dynamics.pathFourMatrix`. -/
@[simp]
theorem transitionMatrix_real_pathFourRel :
    Matrix.transitionMatrix ℝ PathFourRel = pathFourMatrix.map (Nat.cast : ℕ → ℝ) := by
  rw [← Matrix.transitionMatrix_map (Nat.castRingHom ℝ) PathFourRel,
    transitionMatrix_nat_pathFourRel]
  rfl

/-- Explicit closed form of `Dynamics.pathFourMatrix ^ 2`. -/
def pathFourMatrixSq : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 2 => 1
    | 1, 1 => 2
    | 1, 3 => 1
    | 2, 0 => 1
    | 2, 2 => 2
    | 3, 1 => 1
    | 3, 3 => 1
    | _, _ => 0

/-- Definitional unfolding of `Dynamics.pathFourMatrixSq`. -/
lemma pathFourMatrixSq_def :
    pathFourMatrixSq =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 2 => 1
        | 1, 1 => 2
        | 1, 3 => 1
        | 2, 0 => 1
        | 2, 2 => 2
        | 3, 1 => 1
        | 3, 3 => 1
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `Dynamics.pathFourMatrixSq`. -/
@[simp, grind =]
lemma pathFourMatrixSq_apply (i j : Fin 4) :
    pathFourMatrixSq i j =
      match i.1, j.1 with
      | 0, 0 => 1
      | 0, 2 => 1
      | 1, 1 => 2
      | 1, 3 => 1
      | 2, 0 => 1
      | 2, 2 => 2
      | 3, 1 => 1
      | 3, 3 => 1
      | _, _ => 0 := rfl

/-- Exact formula `pathFourMatrix ^ 2 = pathFourMatrixSq`. -/
theorem pathFourMatrix_pow_two : pathFourMatrix ^ 2 = pathFourMatrixSq := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Explicit closed form of `Dynamics.pathFourMatrix ^ 3`. -/
def pathFourMatrixCube : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 1 => 2
    | 0, 3 => 1
    | 1, 0 => 2
    | 1, 2 => 3
    | 2, 1 => 3
    | 2, 3 => 2
    | 3, 0 => 1
    | 3, 2 => 2
    | _, _ => 0

/-- Definitional unfolding of `Dynamics.pathFourMatrixCube`. -/
lemma pathFourMatrixCube_def :
    pathFourMatrixCube =
      Matrix.of fun i j : Fin 4 ↦
        match i.1, j.1 with
        | 0, 1 => 2
        | 0, 3 => 1
        | 1, 0 => 2
        | 1, 2 => 3
        | 2, 1 => 3
        | 2, 3 => 2
        | 3, 0 => 1
        | 3, 2 => 2
        | _, _ => 0 := rfl

/-- Entrywise evaluation of `Dynamics.pathFourMatrixCube`. -/
@[simp, grind =]
lemma pathFourMatrixCube_apply (i j : Fin 4) :
    pathFourMatrixCube i j =
      match i.1, j.1 with
      | 0, 1 => 2
      | 0, 3 => 1
      | 1, 0 => 2
      | 1, 2 => 3
      | 2, 1 => 3
      | 2, 3 => 2
      | 3, 0 => 1
      | 3, 2 => 2
      | _, _ => 0 := rfl

/-- Exact formula `pathFourMatrix ^ 3 = pathFourMatrixCube`. -/
theorem pathFourMatrix_pow_three : pathFourMatrix ^ 3 = pathFourMatrixCube := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

end PathFourMatrix

/-! ### 2. Irreducibility, bipartite parity, state/matrix period, and non-primitivity -/

section IrreducibilityAndPeriod

/-- `Dynamics.pathFourMatrix` is irreducible in `ℕ`: every pair `(i, j)` has a strictly positive
entry in `pathFourMatrix ^ 2` (same parity) or `pathFourMatrix ^ 3` (opposite parity). -/
theorem isIrreducibleNat_pathFourMatrix : pathFourMatrix.IsIrreducibleNat := by
  rw [Matrix.isIrreducibleNat_iff_pow]
  intro i j
  fin_cases i <;> fin_cases j
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩
  · exact ⟨3, by omega, by rw [pathFourMatrix_pow_three]; decide⟩
  · exact ⟨2, by omega, by rw [pathFourMatrix_pow_two]; decide⟩

/-- The `ℝ`-valued transition matrix of `Dynamics.PathFourRel` is irreducible. -/
theorem isIrreducible_transitionMatrix_pathFourRel :
    (Matrix.transitionMatrix ℝ PathFourRel).IsIrreducible := by
  rw [transitionMatrix_real_pathFourRel, Matrix.isIrreducible_map_natCast_iff]
  exact isIrreducibleNat_pathFourMatrix

/-- Bipartite walk parity: if `(pathFourMatrix ^ n) i j > 0`, then `i.val + j.val + n` is even. -/
theorem even_add_of_pathFourMatrix_pow_pos {n : ℕ} {i j : Fin 4}
    (hpos : 0 < (pathFourMatrix ^ n) i j) : Even (i.val + j.val + n) := by
  induction n generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply] at hpos
    by_cases hij : i = j
    · subst hij; exact ⟨i.val, by omega⟩
    · rw [ite_eq_right hij] at hpos; exact False.elim (lt_irrefl 0 hpos)
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨k, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hmul : 0 < (pathFourMatrix ^ n) i k * pathFourMatrix k j := Nat.pos_of_ne_zero hterm
    have h1 : 0 < (pathFourMatrix ^ n) i k := Nat.pos_of_mul_pos_right hmul
    have h2 : 0 < pathFourMatrix k j := Nat.pos_of_mul_pos_left hmul
    have hih := ih h1
    rw [pathFourMatrix_apply] at h2
    split_ifs at h2 with hkj
    · rw [Nat.even_iff] at hih ⊢
      omega
    · exact False.elim (lt_irrefl 0 h2)

private lemma pathFourMatrix_pow_two_mul_succ_diag_pos (m : ℕ) (i : Fin 4) :
    0 < (pathFourMatrix ^ (2 * (m + 1))) i i := by
  induction m with
  | zero =>
    rw [zero_add, mul_one, pathFourMatrix_pow_two]
    fin_cases i <;> decide
  | succ m ih =>
    rw [show 2 * (m + 1 + 1) = 2 * (m + 1) + 2 by omega, pow_add, Matrix.mul_apply]
    have hdiag : 0 < (pathFourMatrix ^ 2) i i := by
      rw [pathFourMatrix_pow_two]
      fin_cases i <;> decide
    exact lt_of_lt_of_le (Nat.mul_pos ih hdiag)
      (Finset.single_le_sum (f := fun j ↦ (pathFourMatrix ^ (2 * (m + 1))) i j *
        (pathFourMatrix ^ 2) j i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))

/-- Diagonal return positivity characterization for `Dynamics.pathFourMatrix`: for every `n ≥ 1`
and state `i : Fin 4`, `(pathFourMatrix ^ n) i i > 0` if and only if `n` is even. -/
theorem pathFourMatrix_pow_diag_pos_iff_even {n : ℕ} (hn : 1 ≤ n) (i : Fin 4) :
    0 < (pathFourMatrix ^ n) i i ↔ Even n := by
  refine ⟨fun hpos ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
  · have he := even_add_of_pathFourMatrix_pow_pos hpos
    rw [Nat.even_iff] at he ⊢
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [show n = 2 * (m + 1) by omega]
    exact pathFourMatrix_pow_two_mul_succ_diag_pos m i

private lemma sSup_natCast_commonDivisors_eq_top_iff {P : ℕ → Prop} (hP : ∀ m, P m → 1 ≤ m) :
    sSup (((↑) : ℕ → ℕ∞) '' {d : ℕ | ∀ m, P m → d ∣ m}) = ⊤ ↔ ∀ m, ¬ P m := by
  let D : Set ℕ := {d : ℕ | ∀ m, P m → d ∣ m}
  refine ⟨fun htop m hm ↦ ?_, fun hnone ↦ ENat.eq_top_iff_forall_ge.mpr fun d ↦ ?_⟩
  · have hm_pos : 1 ≤ m := hP m hm
    have hle : sSup (((↑) : ℕ → ℕ∞) '' D) ≤ (m : ℕ∞) := by
      refine sSup_le ?_
      rintro _ ⟨d, hd, rfl⟩
      exact ENat.natCast_le_natCast.mpr (Nat.le_of_dvd hm_pos (hd m hm))
    rw [htop] at hle
    exact (ENat.natCast_lt_top m).not_ge hle
  · exact le_sSup ⟨d, fun m hm ↦ False.elim (hnone m hm), rfl⟩

private lemma exists_natCast_sSup_commonDivisors_of_exists {P : ℕ → Prop}
    (hP : ∀ m, P m → 1 ≤ m) (hex : ∃ m, P m) :
    ∃ g : ℕ, sSup (((↑) : ℕ → ℕ∞) '' {d : ℕ | ∀ m, P m → d ∣ m}) = (g : ℕ∞) ∧
      1 ≤ g ∧ ∀ d : ℕ, d ∣ g ↔ ∀ m, P m → d ∣ m := by
  let D : Set ℕ := {d : ℕ | ∀ m, P m → d ∣ m}
  let E : Set ℕ∞ := ((↑) : ℕ → ℕ∞) '' D
  obtain ⟨m₀, hm₀⟩ := hex
  have hm₀_pos : 0 < m₀ := hP m₀ hm₀
  have h1_mem : (1 : ℕ) ∈ D := fun _ _ ↦ one_dvd _
  have hlt_top : sSup E < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    exact (sSup_natCast_commonDivisors_eq_top_iff hP).mp htop m₀ hm₀
  obtain ⟨g, hg_mem, hg_eq⟩ :=
    @ENat.sSup_mem_of_nonempty_of_lt_top E ⟨_, 1, h1_mem, rfl⟩ hlt_top
  have hg_pos : 1 ≤ g := by
    have h1_le : ((1 : ℕ) : ℕ∞) ≤ (g : ℕ∞) := hg_eq ▸ le_sSup ⟨1, h1_mem, rfl⟩
    exact ENat.natCast_le_natCast.mp h1_le
  refine ⟨g, hg_eq.symm, hg_pos, fun d ↦ ⟨fun hdg m hm ↦ hdg.trans (hg_mem m hm), fun hd ↦ ?_⟩⟩
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by
    have hdiv := hd m₀ hm₀
    rw [hd0, zero_dvd_iff] at hdiv
    omega
  have hlcm_mem : Nat.lcm d g ∈ D := fun m hm ↦ Nat.lcm_dvd (hd m hm) (hg_mem m hm)
  have hlcm_le : Nat.lcm d g ≤ g := by
    have hle : ((Nat.lcm d g : ℕ) : ℕ∞) ≤ (g : ℕ∞) :=
      hg_eq ▸ le_sSup ⟨Nat.lcm d g, hlcm_mem, rfl⟩
    exact ENat.natCast_le_natCast.mp hle
  have hle_lcm : g ≤ Nat.lcm d g :=
    Nat.le_of_dvd (Nat.lcm_pos hd_pos hg_pos) (Nat.dvd_lcm_right d g)
  have heq : Nat.lcm d g = g := le_antisymm hlcm_le hle_lcm
  rw [← heq]
  exact Nat.dvd_lcm_left d g

private lemma sSup_natCast_commonDivisors_eq_natCast_iff {P : ℕ → Prop} (hP : ∀ m, P m → 1 ≤ m)
    {p : ℕ} :
    sSup (((↑) : ℕ → ℕ∞) '' {d : ℕ | ∀ m, P m → d ∣ m}) = (p : ℕ∞) ↔
      1 ≤ p ∧ ∀ d : ℕ, d ∣ p ↔ ∀ m, P m → d ∣ m := by
  refine ⟨fun hp ↦ ?_, fun ⟨hp_pos, hp_iff⟩ ↦ ?_⟩
  · have hex : ∃ m, P m := by
      by_contra hno
      push Not at hno
      have htop := (sSup_natCast_commonDivisors_eq_top_iff hP).mpr hno
      rw [hp] at htop
      exact ENat.natCast_ne_top p htop
    obtain ⟨g, hg_eq, hg_pos, hg_iff⟩ := exists_natCast_sSup_commonDivisors_of_exists hP hex
    have hpg : p = g := ENat.natCast_inj.mp (hp.symm.trans hg_eq)
    subst hpg
    exact ⟨hg_pos, hg_iff⟩
  · have hex : ∃ m, P m := by
      by_contra hno
      push Not at hno
      have h0 : 0 ∣ p := (hp_iff 0).mpr fun m hm ↦ False.elim (hno m hm)
      rw [zero_dvd_iff] at h0
      omega
    obtain ⟨g, hg_eq, _, hg_iff⟩ := exists_natCast_sSup_commonDivisors_of_exists hP hex
    have hgp : g ∣ p := (hp_iff g).mpr ((hg_iff g).mp dvd_rfl)
    have hpg : p ∣ g := (hg_iff p).mpr ((hp_iff p).mp dvd_rfl)
    rw [hg_eq, Nat.dvd_antisymm hgp hpg]

/-- The period of state `i` for a square `ℕ`-matrix `M`, valued in `ℕ∞` and defined as the
supremum of all common divisors `d : ℕ` (cast to `ℕ∞`) of return times `n ≥ 1` with
`0 < (M.natPow n) i i`, taking `⊤` when no positive-length return from `i` to `i` exists. -/
noncomputable def matrixStatePeriod {A : Type*} [Fintype A] (M : Matrix A A ℕ) (i : A) : ℕ∞ :=
  sSup (((↑) : ℕ → ℕ∞) '' {d : ℕ | ∀ n ≥ 1, 0 < (M.natPow n) i i → d ∣ n})

/-- Definitional unfolding of `Dynamics.matrixStatePeriod`. -/
lemma matrixStatePeriod_def {A : Type*} [Fintype A] (M : Matrix A A ℕ) (i : A) :
    matrixStatePeriod M i =
      sSup (((↑) : ℕ → ℕ∞) '' {d : ℕ | ∀ n ≥ 1, 0 < (M.natPow n) i i → d ∣ n}) := rfl

/-- `Dynamics.matrixStatePeriod M i = ⊤` if and only if no positive-length return from `i` to `i`
exists. -/
theorem matrixStatePeriod_eq_top_iff {A : Type*} [Fintype A] {M : Matrix A A ℕ} {i : A} :
    matrixStatePeriod M i = ⊤ ↔ ∀ n ≥ 1, (M.natPow n) i i = 0 := by
  let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ 0 < (M.natPow n) i i
  have hset : {d : ℕ | ∀ n ≥ 1, 0 < (M.natPow n) i i → d ∣ n} = {d : ℕ | ∀ n, P n → d ∣ n} := by
    ext d
    exact ⟨fun hd n ⟨hn, hpos⟩ ↦ hd n hn hpos, fun hd n hn hpos ↦ hd n ⟨hn, hpos⟩⟩
  rw [matrixStatePeriod_def, hset, sSup_natCast_commonDivisors_eq_top_iff fun _ h ↦ h.1]
  refine ⟨fun h n hn ↦ by_contra fun hne ↦ h n ⟨hn, Nat.pos_of_ne_zero hne⟩,
    fun h n ⟨hn, hpos⟩ ↦ ?_⟩
  rw [h n hn] at hpos
  exact lt_irrefl 0 hpos

/-- Finite-value characterization of `Dynamics.matrixStatePeriod`: `matrixStatePeriod M i = p`
(in `ℕ∞`) if and only if `1 ≤ p` and the divisors of `p` are precisely the common divisors of all
positive-length return times `n ≥ 1` of state `i`. -/
theorem matrixStatePeriod_eq_natCast_iff {A : Type*} [Fintype A] {M : Matrix A A ℕ} {i : A}
    {p : ℕ} :
    matrixStatePeriod M i = (p : ℕ∞) ↔
      1 ≤ p ∧ ∀ d : ℕ, d ∣ p ↔ ∀ n ≥ 1, 0 < (M.natPow n) i i → d ∣ n := by
  let P : ℕ → Prop := fun n ↦ 1 ≤ n ∧ 0 < (M.natPow n) i i
  have hset : {d : ℕ | ∀ n ≥ 1, 0 < (M.natPow n) i i → d ∣ n} = {d : ℕ | ∀ n, P n → d ∣ n} := by
    ext d
    exact ⟨fun hd n ⟨hn, hpos⟩ ↦ hd n hn hpos, fun hd n hn hpos ↦ hd n ⟨hn, hpos⟩⟩
  rw [matrixStatePeriod_def, hset, sSup_natCast_commonDivisors_eq_natCast_iff fun _ h ↦ h.1]
  exact and_congr_right' (forall_congr' fun d ↦ iff_congr Iff.rfl
    ⟨fun hd n hn hpos ↦ hd n ⟨hn, hpos⟩, fun hd n ⟨hn, hpos⟩ ↦ hd n hn hpos⟩)

/-- The period of a square `ℕ`-matrix `M`, valued in `ℕ∞` and defined as the supremum of all
common divisors `d : ℕ` (cast to `ℕ∞`) of the finite state periods `matrixStatePeriod M i = k`,
taking `⊤` when every state has period `⊤`. -/
noncomputable def matrixPeriod {A : Type*} [Fintype A] (M : Matrix A A ℕ) : ℕ∞ :=
  sSup (((↑) : ℕ → ℕ∞) '' {d : ℕ | ∀ (i : A) (k : ℕ), matrixStatePeriod M i = (k : ℕ∞) → d ∣ k})

/-- Definitional unfolding of `Dynamics.matrixPeriod`. -/
lemma matrixPeriod_def {A : Type*} [Fintype A] (M : Matrix A A ℕ) :
    matrixPeriod M =
      sSup (((↑) : ℕ → ℕ∞) ''
        {d : ℕ | ∀ (i : A) (k : ℕ), matrixStatePeriod M i = (k : ℕ∞) → d ∣ k}) := rfl

/-- `Dynamics.matrixPeriod M = ⊤` if and only if every state of `M` has period `⊤`. -/
theorem matrixPeriod_eq_top_iff {A : Type*} [Fintype A] {M : Matrix A A ℕ} :
    matrixPeriod M = ⊤ ↔ ∀ i : A, matrixStatePeriod M i = ⊤ := by
  let P : ℕ → Prop := fun k ↦ ∃ i : A, matrixStatePeriod M i = (k : ℕ∞)
  have hP : ∀ k, P k → 1 ≤ k := fun k ⟨i, hi⟩ ↦ (matrixStatePeriod_eq_natCast_iff.mp hi).1
  have hset : {d : ℕ | ∀ (i : A) (k : ℕ), matrixStatePeriod M i = (k : ℕ∞) → d ∣ k} =
      {d : ℕ | ∀ k, P k → d ∣ k} := by
    ext d
    exact ⟨fun hd k ⟨i, hi⟩ ↦ hd i k hi, fun hd i k hi ↦ hd k ⟨i, hi⟩⟩
  rw [matrixPeriod_def, hset, sSup_natCast_commonDivisors_eq_top_iff hP]
  refine ⟨fun h i ↦ ENat.eq_top_iff_forall_ne.mpr fun k hk ↦ h k ⟨i, hk.symm⟩,
    fun h k ⟨i, hi⟩ ↦ ?_⟩
  rw [h i] at hi
  exact ENat.top_ne_natCast k hi

/-- Finite-value characterization of `Dynamics.matrixPeriod`: `matrixPeriod M = p` (in `ℕ∞`) if
and only if at least one state has finite period, `1 ≤ p`, and the divisors of `p` are precisely
the common divisors of all finite state periods of `M`. -/
theorem matrixPeriod_eq_natCast_iff {A : Type*} [Fintype A] {M : Matrix A A ℕ} {p : ℕ} :
    matrixPeriod M = (p : ℕ∞) ↔
      (∃ i : A, matrixStatePeriod M i ≠ ⊤) ∧ 1 ≤ p ∧
        ∀ d : ℕ, d ∣ p ↔ ∀ (i : A) (k : ℕ), matrixStatePeriod M i = (k : ℕ∞) → d ∣ k := by
  let P : ℕ → Prop := fun k ↦ ∃ i : A, matrixStatePeriod M i = (k : ℕ∞)
  have hP : ∀ k, P k → 1 ≤ k := fun k ⟨i, hi⟩ ↦ (matrixStatePeriod_eq_natCast_iff.mp hi).1
  have hset : {d : ℕ | ∀ (i : A) (k : ℕ), matrixStatePeriod M i = (k : ℕ∞) → d ∣ k} =
      {d : ℕ | ∀ k, P k → d ∣ k} := by
    ext d
    exact ⟨fun hd k ⟨i, hi⟩ ↦ hd i k hi, fun hd i k hi ↦ hd k ⟨i, hi⟩⟩
  rw [matrixPeriod_def, hset, sSup_natCast_commonDivisors_eq_natCast_iff hP]
  have hdiv_iff : (∀ d : ℕ, d ∣ p ↔ ∀ k, P k → d ∣ k) ↔
      (∀ d : ℕ, d ∣ p ↔ ∀ (i : A) (k : ℕ), matrixStatePeriod M i = (k : ℕ∞) → d ∣ k) :=
    forall_congr' fun d ↦ iff_congr Iff.rfl
      ⟨fun hd i k hi ↦ hd k ⟨i, hi⟩, fun hd k ⟨i, hi⟩ ↦ hd i k hi⟩
  rw [hdiv_iff]
  refine ⟨fun ⟨hp_pos, hp_iff⟩ ↦ ⟨?_, hp_pos, hp_iff⟩,
    fun ⟨_, hp_pos, hp_iff⟩ ↦ ⟨hp_pos, hp_iff⟩⟩
  by_contra hno
  push Not at hno
  have h0 : 0 ∣ p := (hp_iff 0).mpr fun i k hi ↦ by
    rw [hno i] at hi
    exact False.elim (ENat.top_ne_natCast k hi)
  rw [zero_dvd_iff] at h0
  omega

/-- Every state `i : Fin 4` of `Dynamics.pathFourMatrix` has period `2` in `ℕ∞`. -/
theorem matrixStatePeriod_pathFourMatrix (i : Fin 4) :
    matrixStatePeriod pathFourMatrix i = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, matrixStatePeriod_eq_natCast_iff]
  refine ⟨by omega, fun d ↦ ⟨fun hd n hn hpos ↦ ?_, fun hd ↦ ?_⟩⟩
  · rw [Matrix.natPow_eq_pow] at hpos
    exact hd.trans (even_iff_two_dvd.mp ((pathFourMatrix_pow_diag_pos_iff_even hn i).mp hpos))
  · refine hd 2 (by omega) ?_
    rw [Matrix.natPow_eq_pow]
    exact (pathFourMatrix_pow_diag_pos_iff_even (by omega) i).mpr ⟨1, rfl⟩

/-- The matrix period of `Dynamics.pathFourMatrix` equals `2` in `ℕ∞`. -/
theorem matrixPeriod_pathFourMatrix : matrixPeriod pathFourMatrix = 2 := by
  rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, matrixPeriod_eq_natCast_iff]
  refine ⟨⟨0, ?_⟩, by omega, fun d ↦ ⟨fun hd i k hik ↦ ?_, fun hd ↦ hd 0 2 ?_⟩⟩
  · rw [matrixStatePeriod_pathFourMatrix]
    exact ENat.ofNat_ne_top 2
  · rw [matrixStatePeriod_pathFourMatrix] at hik
    have hk : 2 = k := ENat.natCast_inj.mp hik
    exact hk ▸ hd
  · exact matrixStatePeriod_pathFourMatrix 0

/-- `Dynamics.pathFourMatrix` is not primitive in `ℕ`. -/
theorem not_isPrimitiveNat_pathFourMatrix : ¬ pathFourMatrix.IsPrimitiveNat := by
  rw [Matrix.isPrimitiveNat_iff_pow]
  rintro ⟨K, _, hpos⟩
  have h00 : Even (0 + 0 + K) := even_add_of_pathFourMatrix_pow_pos (hpos 0 0)
  have h01 : Even (0 + 1 + K) := even_add_of_pathFourMatrix_pow_pos (hpos 0 1)
  rw [Nat.even_iff] at h00 h01
  change (0 + 0 + K) % 2 = 0 at h00
  change (0 + 1 + K) % 2 = 0 at h01
  omega

/-- The `ℝ`-valued transition matrix of `Dynamics.PathFourRel` is not primitive. -/
theorem not_isPrimitive_transitionMatrix_pathFourRel :
    ¬ (Matrix.transitionMatrix ℝ PathFourRel).IsPrimitive := by
  rw [transitionMatrix_real_pathFourRel, Matrix.isPrimitive_map_natCast_iff]
  exact not_isPrimitiveNat_pathFourMatrix

end IrreducibilityAndPeriod

/-! ### 3. The two-sided shift on `TwoSidedMarkovSpace PathFourRel` and hyperspace failure -/

section PathFourShift

/-- The two-sided admissible locus of `Dynamics.PathFourRel` coincides with the carrier of
`SymbolicDynamics.FullShift.twoSidedMarkovShift Dynamics.pathFourMatrix`. -/
theorem twoSidedMarkovSet_pathFourRel_eq :
    {ω : ℤ → Fin 4 | IsTwoSidedMarkovAdmissible PathFourRel ω} =
      (SymbolicDynamics.FullShift.twoSidedMarkovShift pathFourMatrix : Set (ℤ → Fin 4)) := by
  ext ω
  simp only [Set.mem_ofPred_eq, isTwoSidedMarkovAdmissible_iff, pathFourRel_iff,
    SymbolicDynamics.FullShift.mem_twoSidedMarkovShift_iff, SetLike.mem_coe]

/-- Membership characterization bridging `Dynamics.IsTwoSidedMarkovAdmissible PathFourRel` and
`SymbolicDynamics.FullShift.twoSidedMarkovShift Dynamics.pathFourMatrix`. -/
theorem mem_twoSidedMarkovShift_pathFourMatrix_iff {ω : ℤ → Fin 4} :
    IsTwoSidedMarkovAdmissible PathFourRel ω ↔
      ω ∈ SymbolicDynamics.FullShift.twoSidedMarkovShift pathFourMatrix := by
  simp only [isTwoSidedMarkovAdmissible_iff, pathFourRel_iff,
    SymbolicDynamics.FullShift.mem_twoSidedMarkovShift_iff]

private def pathFourWitnessSeq (m : ℕ) (k : ℤ) : Fin 4 :=
  if k % 2 = 0 then (if k ≤ (2 * m : ℤ) then 0 else 2) else 1

private lemma pathFourWitnessSeq_even_le {m : ℕ} {k : ℤ} (he : k % 2 = 0)
    (hle : k ≤ (2 * m : ℤ)) : pathFourWitnessSeq m k = 0 := by
  simp [pathFourWitnessSeq, he, hle]

private lemma pathFourWitnessSeq_even_gt {m : ℕ} {k : ℤ} (he : k % 2 = 0)
    (hgt : (2 * m : ℤ) < k) : pathFourWitnessSeq m k = 2 := by
  simp [pathFourWitnessSeq, he, not_le.mpr hgt]

private lemma pathFourWitnessSeq_admissible (m : ℕ) :
    IsTwoSidedMarkovAdmissible PathFourRel (pathFourWitnessSeq m) := by
  intro k
  rw [pathFourRel_iff_adj]
  dsimp only [pathFourWitnessSeq]
  by_cases hk : k % 2 = 0
  · have hk1 : (k + 1) % 2 ≠ 0 := by omega
    rw [ite_eq_left hk, ite_eq_right hk1]
    split_ifs <;> decide
  · have hk1 : (k + 1) % 2 = 0 := by omega
    rw [ite_eq_right hk, ite_eq_left hk1]
    split_ifs <;> decide

/-- The two-sided Markov shift space `Dynamics.TwoSidedMarkovSpace Dynamics.PathFourRel` is
infinite. -/
instance instInfinitePathFourSpace : Infinite (TwoSidedMarkovSpace PathFourRel) := by
  let f : ℕ → TwoSidedMarkovSpace PathFourRel :=
    fun m ↦ ⟨pathFourWitnessSeq m, pathFourWitnessSeq_admissible m⟩
  refine Infinite.of_injective f fun m₁ m₂ hm ↦ ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hval := congrFun (congrArg Subtype.val hm) (2 * (m₁ : ℤ) + 2)
    have he : (2 * (m₁ : ℤ) + 2) % 2 = 0 := by omega
    change pathFourWitnessSeq m₁ (2 * (m₁ : ℤ) + 2) = pathFourWitnessSeq m₂ (2 * (m₁ : ℤ) + 2)
      at hval
    rw [pathFourWitnessSeq_even_gt he (by omega),
      pathFourWitnessSeq_even_le he (by omega)] at hval
    exact absurd hval (by decide)
  · have hval := congrFun (congrArg Subtype.val hm) (2 * (m₂ : ℤ) + 2)
    have he : (2 * (m₂ : ℤ) + 2) % 2 = 0 := by omega
    change pathFourWitnessSeq m₁ (2 * (m₂ : ℤ) + 2) = pathFourWitnessSeq m₂ (2 * (m₂ : ℤ) + 2)
      at hval
    rw [pathFourWitnessSeq_even_le he (by omega),
      pathFourWitnessSeq_even_gt he (by omega)] at hval
    exact absurd hval (by decide)

attribute [local instance] twoSidedMarkovMetricSpace

/-- The two-sided Markov shift on `Dynamics.TwoSidedMarkovSpace PathFourRel` equipped with
`Dynamics.twoSidedMarkovMetricSpace PathFourRel` has the two-sided shadowing property. -/
theorem hasTwoSidedShadowing_pathFourShift :
    HasTwoSidedShadowing (twoSidedMarkovShift PathFourRel) :=
  hasTwoSidedShadowing_twoSidedMarkovShift PathFourRel

/-- The two-sided Markov shift on `Dynamics.TwoSidedMarkovSpace PathFourRel` is topologically
transitive. -/
theorem isTopologicallyTransitive_pathFourShift :
    IsTopologicallyTransitive ⇑(twoSidedMarkovShift PathFourRel) :=
  isTopologicallyTransitive_iff.mpr
    (isTopologicallyTransitive_twoSidedMarkovShift_of_isIrreducible
      isIrreducible_transitionMatrix_pathFourRel)

/-- The two-sided Markov shift on `Dynamics.TwoSidedMarkovSpace PathFourRel` equipped with
`Dynamics.twoSidedMarkovMetricSpace PathFourRel` has the gluing-orbit property. -/
theorem hasGluingOrbit_pathFourShift :
    HasGluingOrbit ⇑(twoSidedMarkovShift PathFourRel) :=
  hasTwoSidedShadowing_pathFourShift.hasGluingOrbit isTopologicallyTransitive_pathFourShift

/-- The two-sided Markov shift on `Dynamics.TwoSidedMarkovSpace PathFourRel` is not topologically
mixing. -/
theorem not_isTopologicallyMixing_pathFourShift :
    ¬ IsTopologicallyMixing ⇑(twoSidedMarkovShift PathFourRel) := by
  intro hmix
  let w₀ : Fin 1 → Fin 4 := fun _ ↦ 0
  let U : Set (TwoSidedMarkovSpace PathFourRel) := markovWordCylinder PathFourRel 0 w₀
  have hU_open : IsOpen U := isOpen_markovWordCylinder PathFourRel 0 w₀
  have hU_ne : U.Nonempty := by
    refine ⟨⟨fun k ↦ if k % 2 = 0 then 0 else 1, fun k ↦ ?_⟩, fun j ↦ ?_⟩
    · rw [pathFourRel_iff_adj]
      dsimp only
      by_cases hk : k % 2 = 0
      · rw [ite_eq_left hk, ite_eq_right (by omega : (k + 1) % 2 ≠ 0)]; decide
      · rw [ite_eq_right hk, ite_eq_left (by omega : (k + 1) % 2 = 0)]; decide
    · obtain rfl := Fin.eq_zero j
      simp [w₀]
  obtain ⟨N, hN⟩ := isTopologicallyMixing_iff.mp hmix U U hU_open hU_ne hU_open hU_ne
  let n : ℕ := 2 * N + 1
  obtain ⟨_, ⟨ω, hωU, rfl⟩, hωnU⟩ := hN n (by omega)
  have h0 : ω.1 0 = 0 := by
    simpa [U, w₀] using (mem_markovWordCylinder_iff.mp hωU) 0
  have hn : ω.1 (n : ℤ) = 0 := by
    have hmem := (mem_markovWordCylinder_iff.mp hωnU) 0
    simpa [w₀, twoSidedMarkovShift_iterate_coe_apply] using hmem
  let w : Fin (n + 1) → Fin 4 := fun j ↦ ω.1 (0 + (j : ℤ))
  have hw : IsMarkovWord PathFourRel w ∧ w 0 = 0 ∧ w (Fin.last n) = 0 :=
    ⟨isMarkovWord_of_twoSidedMarkovSpace ω 0 n, by simpa [w] using h0, by simpa [w] using hn⟩
  have hcard_pos : 0 < Nat.card
      {v : Fin (n + 1) → Fin 4 | IsMarkovWord PathFourRel v ∧ v 0 = 0 ∧ v (Fin.last n) = 0} :=
    Nat.card_pos_iff.mpr ⟨⟨w, hw⟩, Subtype.finite⟩
  rw [← pow_transitionMatrix_nat_apply_eq_card PathFourRel n 0 0,
    transitionMatrix_nat_pathFourRel] at hcard_pos
  have heven : Even n := (pathFourMatrix_pow_diag_pos_iff_even (by omega) 0).mp hcard_pos
  rw [Nat.even_iff] at heven
  dsimp only [n] at heven
  omega

/-- The induced hyperspace map `(Dynamics.twoSidedMarkovShift PathFourRel).nonemptyCompactsMap` on
`TopologicalSpace.NonemptyCompacts (Dynamics.TwoSidedMarkovSpace PathFourRel)` equipped with the
Hausdorff metric of `Dynamics.twoSidedMarkovMetricSpace PathFourRel` does not have the
gluing-orbit property. -/
theorem not_hasGluingOrbit_nonemptyCompactsMap_pathFourShift :
    ¬ HasGluingOrbit ⇑(twoSidedMarkovShift PathFourRel).nonemptyCompactsMap :=
  not_hasGluingOrbit_nonemptyCompactsMap_of_not_isTopologicallyMixing
    not_isTopologicallyMixing_pathFourShift

/-- Summary theorem bundling all properties of the bidirectional 4-vertex path shift on
`Dynamics.TwoSidedMarkovSpace Dynamics.PathFourRel` equipped with
`Dynamics.twoSidedMarkovMetricSpace Dynamics.PathFourRel`: it is an infinite compact metric
two-sided shift of finite type that is topologically transitive and satisfies two-sided shadowing
and the gluing-orbit property, yet fails topological mixing and fails the hyperspace gluing-orbit
property for `nonemptyCompactsMap`. -/
theorem pathFourShift_summary :
    Infinite (TwoSidedMarkovSpace PathFourRel) ∧
      CompactSpace (TwoSidedMarkovSpace PathFourRel) ∧
      IsTopologicallyTransitive ⇑(twoSidedMarkovShift PathFourRel) ∧
      HasTwoSidedShadowing (twoSidedMarkovShift PathFourRel) ∧
      HasGluingOrbit ⇑(twoSidedMarkovShift PathFourRel) ∧
      ¬ IsTopologicallyMixing ⇑(twoSidedMarkovShift PathFourRel) ∧
      ¬ HasGluingOrbit ⇑(twoSidedMarkovShift PathFourRel).nonemptyCompactsMap :=
  ⟨instInfinitePathFourSpace, inferInstance, isTopologicallyTransitive_pathFourShift,
    hasTwoSidedShadowing_pathFourShift, hasGluingOrbit_pathFourShift,
    not_isTopologicallyMixing_pathFourShift, not_hasGluingOrbit_nonemptyCompactsMap_pathFourShift⟩

end PathFourShift

end Papers.arxiv_2405_17574
