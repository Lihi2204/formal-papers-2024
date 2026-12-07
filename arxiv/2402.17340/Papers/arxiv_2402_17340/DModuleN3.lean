module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroyuki Ochiai, "A D-module approach to
   invariant distributions with finitely many orbits", arXiv:2402.17340 (v2),
   https://arxiv.org/abs/2402.17340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2402_17340.DModuleN3BYX

/-!
# Sections $T_l$, Ideals $\mathcal{I}_{1l}$ and $\mathcal{I}''_l$, and Annihilator Theorem ($n=3$)

Formalization of the sections $T_l \in \mathcal{B}_{Y|X}$, the direct-sum isomorphism
$\mathcal{D}/\mathcal{I}''_l \simeq \mathcal{M}'_l \oplus \mathcal{M}'_{l+1}$, and the annihilator
and simplicity theorem for $\mathcal{M}_{1l} = \mathcal{D}/\mathcal{I}_{1l}$ in Section 3.1 of
Hiroyuki Ochiai, *A D-module approach to invariant distributions with finitely many orbits*
(`arXiv:2402.17340v2`), under standard Lean axioms:

- Alternative operator expressions and nonvanishing of
  $T_l = (z_2 \partial_3 + z_4 \partial_5)^l z_2 z_5 \delta(z_3, z_6) \in \mathcal{B}_{Y|X}$.
- The left ideals $\mathcal{I}_{1l}, \mathcal{I}''_l \subset W_{\mathrm{Fin}\,6}(\mathbb{C})$,
  the right-multiplication inclusions $\mathcal{I}''_l z_4 \subset \mathcal{I}'_l$,
  $\mathcal{I}''_l z_5 \subset \mathcal{I}'_{l+1}$, $\mathcal{I}'_l \partial_4 \subset
  \mathcal{I}''_l$, and $\mathcal{I}'_{l+1} \partial_5 \subset \mathcal{I}''_l$, and the
  isomorphism $\phi : \mathcal{D}/\mathcal{I}''_l \xrightarrow{\sim}
  \mathcal{M}'_l \oplus \mathcal{M}'_{l+1}$.
- Simplicity and holonomicity of $\mathcal{M}_{1l} = \mathcal{D}/\mathcal{I}_{1l}$,
  $\mathrm{Ann}(T_l) = \mathcal{I}_{1l}$, and the $\mathcal{D}$-module isomorphism
  $\mathcal{M}_{1l} \xrightarrow{\sim} \mathcal{B}_{Y|X}$.

## Main declarations

- `Papers.arxiv_2402_17340.sectionTlN3`,
  `Papers.arxiv_2402_17340.sectionTlN3_succ_eq_sum_deriv`,
  `Papers.arxiv_2402_17340.sectionTlN3_eq_sum_deriv_of_one_le`,
  `Papers.arxiv_2402_17340.sectionTlN3_eq_det_factor`,
  `Papers.arxiv_2402_17340.sectionTlN3_ne_zero`.
- `Papers.arxiv_2402_17340.idealI1N3`, `Papers.arxiv_2402_17340.moduleM1N3`,
  `Papers.arxiv_2402_17340.idealIDoublePrimeN3`, `Papers.arxiv_2402_17340.idealI1N3_eq_sup`,
  `Papers.arxiv_2402_17340.mul_X3_X4_mem_idealIPrimeN3`,
  `Papers.arxiv_2402_17340.mul_D3_D4_mem_idealIDoublePrimeN3`,
  `Papers.arxiv_2402_17340.quotientIDoublePrimeEquiv`.
- `Papers.arxiv_2402_17340.one_notMem_idealI1N3`,
  `Papers.arxiv_2402_17340.instIsSimpleModuleM1N3`,
  `Papers.arxiv_2402_17340.ker_toSpanSingleton_sectionTlN3`,
  `Papers.arxiv_2402_17340.annihilator_sectionTlN3`,
  `Papers.arxiv_2402_17340.moduleM1N3EquivBYX`,
  `Papers.arxiv_2402_17340.isHolonomic_moduleM1N3`.

## Source correspondence

- `main.tex` (§3.1, lines 635–739; `\label{n=3lemma}`).

## Formalization Notes

None in lines 635–739 (for $l = 0$, $z_3^0 = 1 \in \mathcal{I}'_0$ gives $\mathcal{M}'_0 = 0$
while $\mathcal{M}'_l$ is simple and nonzero for $l \ge 1$, leaving
$\mathcal{D}/\mathcal{I}''_0 \simeq \mathcal{M}'_1$ and the proof of `\label{n=3lemma}` valid
verbatim for all $l \ge 0$).
-/

public section

namespace Papers.arxiv_2402_17340

open WeylAlgebra
open scoped Papers.arxiv_2402_17340

private abbrev x6 (i : Fin 6) : WeylAlgebra ℂ (Fin 6) := X ℂ i
private abbrev d6 (i : Fin 6) : WeylAlgebra ℂ (Fin 6) := D ℂ i

private lemma c_smul_mem_leftIdeal {K : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6))}
    (c : ℂ) {w : WeylAlgebra ℂ (Fin 6)} (hw : w ∈ K) : c • w ∈ K := by
  rw [Algebra.smul_def, ← smul_eq_mul]; exact K.smul_mem _ hw

/-! ### Coordinate-subspace sections $T_l \in \mathcal{B}_{Y|X}$ -/

/-- The section $T_l = (z_2 \partial_3 + z_4 \partial_5)^l z_2 z_5 \delta(z_3, z_6) \in
\mathcal{B}_{Y|X}$. -/
noncomputable def sectionTlN3 (l : ℕ) : moduleBYXN3 :=
  ((X ℂ (1 : Fin 6) * D ℂ 2 + X ℂ 3 * D ℂ 4) ^ l * (X ℂ 1 * X ℂ 4)) • delta36

/-- Unfolding of `sectionTlN3`. -/
theorem sectionTlN3_def (l : ℕ) :
    sectionTlN3 l =
      ((X ℂ (1 : Fin 6) * D ℂ 2 + X ℂ 3 * D ℂ 4) ^ l * (X ℂ 1 * X ℂ 4)) • delta36 := by
  rfl

/-- Base case $T_0 = z_2 z_5 \delta(z_3, z_6)$ of `sectionTlN3`. -/
@[simp]
theorem sectionTlN3_zero : sectionTlN3 0 = (X ℂ (1 : Fin 6) * X ℂ 4) • delta36 := by
  simp [sectionTlN3]

private noncomputable def evalBYX (m : moduleBYXN3) : MvPolynomial (Fin 6) ℂ :=
  moduleBYXN3SemilinearEquiv m

private lemma evalBYX_injective : Function.Injective evalBYX :=
  moduleBYXN3SemilinearEquiv_injective

private lemma evalBYX_zero : evalBYX 0 = 0 := map_zero _

private lemma evalBYX_delta36 : evalBYX delta36 = 1 :=
  moduleBYXN3SemilinearEquiv_delta36

private lemma evalBYX_smul (P : WeylAlgebra ℂ (Fin 6)) (m : moduleBYXN3) :
    evalBYX (P • m) = partialFourier36 P • evalBYX m :=
  moduleBYXN3SemilinearEquiv.map_smulₛₗ P m

private lemma pderiv_X_pow_apply (i j : Fin 6) (n : ℕ) :
    MvPolynomial.pderiv i ((MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ^ n) =
      if j = i then (n : ℂ) • (MvPolynomial.X j) ^ (n - 1) else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, ih, MvPolynomial.pderiv_X]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte, Pi.single_eq_same, mul_one]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ (MvPolynomial.X j) n, smul_mul_assoc]; module
    · simp [hji]

private lemma pderiv_X_eq (i j : Fin 6) :
    MvPolynomial.pderiv i (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) =
      if j = i then 1 else 0 := by
  simpa using pderiv_X_pow_apply i j 1

private noncomputable def fTlPoly : ℕ → MvPolynomial (Fin 6) ℂ
  | 0 => MvPolynomial.X 1 * MvPolynomial.X 4
  | m + 1 =>
      MvPolynomial.X 1 ^ (m + 2) * (-MvPolynomial.X 2) ^ (m + 1) * MvPolynomial.X 4 +
        ((m + 1 : ℕ) : ℂ) • (MvPolynomial.X 1 ^ (m + 1) * (-MvPolynomial.X 2) ^ m *
          MvPolynomial.X 3)

private lemma neg_X2_pow_eq_smul (n : ℕ) :
    (-MvPolynomial.X (2 : Fin 6) : MvPolynomial (Fin 6) ℂ) ^ n =
      ((-1 : ℂ) ^ n) • MvPolynomial.X (2 : Fin 6) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih, MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    simp only [map_mul, map_neg, map_one]; ring

private lemma pderiv_neg_X2_pow (i : Fin 6) (n : ℕ) :
    MvPolynomial.pderiv i ((-MvPolynomial.X (2 : Fin 6) : MvPolynomial (Fin 6) ℂ) ^ n) =
      if i = 2 then -(n : ℂ) • (-MvPolynomial.X (2 : Fin 6)) ^ (n - 1) else 0 := by
  rw [neg_X2_pow_eq_smul, Derivation.map_smul, pderiv_X_pow_apply]
  by_cases hi : i = 2
  · subst hi; simp only [↓reduceIte]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel]
      rw [neg_X2_pow_eq_smul, smul_smul, smul_smul]; congr 1; rw [pow_succ]; ring
  · simp [hi, Ne.symm hi]

private lemma evalBYX_sectionTlN3 (l : ℕ) : evalBYX (sectionTlN3 l) = fTlPoly l := by
  induction l with
  | zero =>
    rw [sectionTlN3_zero, evalBYX_smul, evalBYX_delta36]
    simp [fTlPoly, mul_smul, X_smul_mvPolynomial]
  | succ l ih =>
    have hstep : sectionTlN3 (l + 1) = (x6 1 * d6 2 + x6 3 * d6 4) • sectionTlN3 l := by
      dsimp [sectionTlN3, x6, d6]; rw [pow_succ', mul_assoc, mul_smul]
    rw [hstep, evalBYX_smul, ih]
    have hp1 : partialFourier36 (x6 1) = x6 1 := by simp [x6]
    have hp2 : partialFourier36 (d6 2) = -x6 2 := by simp [d6, x6]
    have hp3 : partialFourier36 (x6 3) = x6 3 := by simp [x6]
    have hp4 : partialFourier36 (d6 4) = d6 4 := by simp [d6]
    rw [map_add, map_mul, map_mul, hp1, hp2, hp3, hp4, add_smul, mul_smul, mul_smul, neg_smul,
      X_smul_mvPolynomial, X_smul_mvPolynomial, X_smul_mvPolynomial, D_smul_mvPolynomial]
    rcases l with _ | m
    · dsimp [fTlPoly]
      simp only [MvPolynomial.pderiv_mul, pderiv_X_eq, ↓reduceIte,
        (by decide : ¬((1 : Fin 6) = 4)), pow_zero, pow_one, Nat.cast_one, one_smul]
      ring
    · rw [fTlPoly, map_add, Derivation.map_smul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul]
      simp only [pderiv_X_pow_apply, pderiv_neg_X2_pow, pderiv_X_eq, ↓reduceIte,
        (by decide : ¬((1 : Fin 6) = 4)), (by decide : ¬((4 : Fin 6) = 2)),
        (by decide : ¬((3 : Fin 6) = 4))]
      dsimp [fTlPoly]
      simp only [MvPolynomial.smul_eq_C_mul, Nat.cast_add, Nat.cast_one, map_add, map_one,
        pow_succ]
      ring

private lemma D_pow_one_neg_X2_eq (k : ℕ) :
    ((-x6 2) ^ k) • (1 : MvPolynomial (Fin 6) ℂ) = (-MvPolynomial.X 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, ih, neg_smul, X_smul_mvPolynomial, pow_succ']; ring

private lemma X1_pow_smul_mvPoly (k : ℕ) (g : MvPolynomial (Fin 6) ℂ) :
    (x6 1 ^ k) • g = MvPolynomial.X 1 ^ k * g := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, ih, X_smul_mvPolynomial, pow_succ']; ring

/-- Expansion $T_{l+1} = z_2^{l+1} (z_2 z_5 \partial_3^{l+1} + (l+1) z_4 \partial_3^l)
\delta(z_3, z_6)$ in $\mathcal{B}_{Y|X}$. -/
theorem sectionTlN3_succ_eq_sum_deriv (l : ℕ) :
    sectionTlN3 (l + 1) =
      (X ℂ (1 : Fin 6) ^ (l + 1) *
        (X ℂ 1 * X ℂ 4 * D ℂ 2 ^ (l + 1) +
          ((l + 1 : ℕ) : ℂ) • (X ℂ 3 * D ℂ 2 ^ l))) • delta36 := by
  apply evalBYX_injective
  rw [evalBYX_sectionTlN3, evalBYX_smul, evalBYX_delta36]
  have hp1 : partialFourier36 (X ℂ (1 : Fin 6)) = x6 1 := by simp [x6]
  have hp2 : partialFourier36 (D ℂ (2 : Fin 6)) = -x6 2 := by simp [x6]
  have hp3 : partialFourier36 (X ℂ (3 : Fin 6)) = x6 3 := by simp [x6]
  have hp4 : partialFourier36 (X ℂ (4 : Fin 6)) = x6 4 := by simp [x6]
  simp only [map_mul, map_add, map_pow, map_smul, hp1, hp2, hp3, hp4]
  rw [mul_smul, add_smul, smul_assoc, mul_smul, mul_smul, mul_smul, D_pow_one_neg_X2_eq,
    D_pow_one_neg_X2_eq, X_smul_mvPolynomial, X_smul_mvPolynomial, X_smul_mvPolynomial,
    X1_pow_smul_mvPoly]
  dsimp [fTlPoly]; simp only [MvPolynomial.smul_eq_C_mul, pow_succ]; ring

/-- Guarded positive-index form
$T_l = z_2^l (z_2 z_5 \partial_3^l + l z_4 \partial_3^{l-1}) \delta(z_3, z_6)$ for $l \ge 1$. -/
theorem sectionTlN3_eq_sum_deriv_of_one_le {l : ℕ} (hl : 1 ≤ l) :
    sectionTlN3 l =
      (X ℂ (1 : Fin 6) ^ l *
        (X ℂ 1 * X ℂ 4 * D ℂ 2 ^ l + (l : ℂ) • (X ℂ 3 * D ℂ 2 ^ (l - 1)))) • delta36 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hl
  simpa using sectionTlN3_succ_eq_sum_deriv m

/-- Determinant-factored form $T_l = (z_2 z_5 - z_3 z_4) (z_2 \partial_3)^l \delta(z_3, z_6)$ for
all $l \in \mathbb{N}$. -/
theorem sectionTlN3_eq_det_factor (l : ℕ) :
    sectionTlN3 l =
      ((X ℂ (1 : Fin 6) * X ℂ 4 - X ℂ 2 * X ℂ 3) * (X ℂ 1 * D ℂ 2) ^ l) • delta36 := by
  apply evalBYX_injective
  rw [evalBYX_sectionTlN3, evalBYX_smul, evalBYX_delta36]
  have hpow : ∀ k : ℕ, ((x6 1 * -x6 2) ^ k) • (1 : MvPolynomial (Fin 6) ℂ) =
      MvPolynomial.X 1 ^ k * (-MvPolynomial.X 2) ^ k := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_smul, ih, mul_smul, neg_smul, X_smul_mvPolynomial, X_smul_mvPolynomial,
        pow_succ', pow_succ']; ring
  have hp1 : partialFourier36 (X ℂ (1 : Fin 6)) = x6 1 := by simp [x6]
  have hp2x : partialFourier36 (X ℂ (2 : Fin 6)) = d6 2 := by simp [d6]
  have hp2d : partialFourier36 (D ℂ (2 : Fin 6)) = -x6 2 := by simp [x6]
  have hp3 : partialFourier36 (X ℂ (3 : Fin 6)) = x6 3 := by simp [x6]
  have hp4 : partialFourier36 (X ℂ (4 : Fin 6)) = x6 4 := by simp [x6]
  simp only [map_mul, map_sub, map_pow, hp1, hp2x, hp2d, hp3, hp4]
  rw [mul_smul, hpow, sub_smul, mul_smul, mul_smul, X_smul_mvPolynomial, X_smul_mvPolynomial,
    X_smul_mvPolynomial, D_smul_mvPolynomial]
  rcases l with _ | m
  · simp [fTlPoly]
  · rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul, pderiv_X_eq, pderiv_X_pow_apply,
      pderiv_neg_X2_pow]
    simp only [(by decide : ¬((3 : Fin 6) = 2)), (by decide : ¬((1 : Fin 6) = 2)), ↓reduceIte,
      Nat.add_sub_cancel, fTlPoly, MvPolynomial.smul_eq_C_mul, map_neg, pow_succ]
    ring

/-- Every section $T_l \in \mathcal{B}_{Y|X}$ ($l \in \mathbb{N}$) is nonzero. -/
theorem sectionTlN3_ne_zero (l : ℕ) : sectionTlN3 l ≠ 0 := by
  intro h0
  have hf : fTlPoly l = 0 := by rw [← evalBYX_sectionTlN3, h0, evalBYX_zero]
  let pt : Fin 6 → ℂ := ![0, 1, -1, 0, 1, 0]
  have hev := congrArg (MvPolynomial.eval pt) hf
  rcases l with _ | m <;> simp [fTlPoly, pt] at hev

/-! ### Left ideals $\mathcal{I}_{1l}, \mathcal{I}''_l$ and direct-sum isomorphism -/

/-- The 13-generator left ideal $\mathcal{I}_{1l} \subset W_{\mathrm{Fin}\,6}(\mathbb{C})$. -/
noncomputable def idealI1N3 (l : ℕ) : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6))
    {D ℂ 0, X ℂ 5, X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
     X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - ((1 + l : ℕ) : ℂ) • 1, X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4,
     D ℂ 1 ^ (l + 1) * D ℂ 3, X ℂ 2 ^ l * D ℂ 3, D ℂ 1 ^ (l + 2) * D ℂ 4, X ℂ 2 ^ (l + 1) * D ℂ 4,
     D ℂ 3 ^ 2, D ℂ 4 ^ 2, D ℂ 3 * D ℂ 4, X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1}

/-- Unfolding of `idealI1N3`. -/
theorem idealI1N3_def (l : ℕ) :
    idealI1N3 l = Submodule.span (WeylAlgebra ℂ (Fin 6))
      {D ℂ 0, X ℂ 5, X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
       X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - ((1 + l : ℕ) : ℂ) • 1, X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4,
       D ℂ 1 ^ (l + 1) * D ℂ 3, X ℂ 2 ^ l * D ℂ 3,
       D ℂ 1 ^ (l + 2) * D ℂ 4, X ℂ 2 ^ (l + 1) * D ℂ 4,
       D ℂ 3 ^ 2, D ℂ 4 ^ 2, D ℂ 3 * D ℂ 4, X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1} := by
  rfl

/-- The quotient left $\mathcal{D}$-module $\mathcal{M}_{1l} = \mathcal{D}/\mathcal{I}_{1l}$ for
$n = 3$. -/
abbrev moduleM1N3 (l : ℕ) : Type := WeylAlgebra ℂ (Fin 6) ⧸ idealI1N3 l

/-- The auxiliary 12-generator left ideal $\mathcal{I}''_l \subset
W_{\mathrm{Fin}\,6}(\mathbb{C})$
generated by all generators of `idealI1N3 l` other than $z_2 \partial_4 + z_3 \partial_5$. -/
noncomputable def idealIDoublePrimeN3 (l : ℕ) :
    Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) :=
  Submodule.span (WeylAlgebra ℂ (Fin 6))
    {D ℂ 0, X ℂ 5, X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
     X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - ((1 + l : ℕ) : ℂ) • 1,
     D ℂ 1 ^ (l + 1) * D ℂ 3, X ℂ 2 ^ l * D ℂ 3, D ℂ 1 ^ (l + 2) * D ℂ 4, X ℂ 2 ^ (l + 1) * D ℂ 4,
     D ℂ 3 ^ 2, D ℂ 4 ^ 2, D ℂ 3 * D ℂ 4, X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1}

/-- Unfolding of `idealIDoublePrimeN3`. -/
theorem idealIDoublePrimeN3_def (l : ℕ) :
    idealIDoublePrimeN3 l = Submodule.span (WeylAlgebra ℂ (Fin 6))
      {D ℂ 0, X ℂ 5, X ℂ 1 * D ℂ 1 + X ℂ 2 * D ℂ 2,
       X ℂ 1 * D ℂ 1 + X ℂ 3 * D ℂ 3 - ((1 + l : ℕ) : ℂ) • 1,
       D ℂ 1 ^ (l + 1) * D ℂ 3, X ℂ 2 ^ l * D ℂ 3,
       D ℂ 1 ^ (l + 2) * D ℂ 4, X ℂ 2 ^ (l + 1) * D ℂ 4,
       D ℂ 3 ^ 2, D ℂ 4 ^ 2, D ℂ 3 * D ℂ 4, X ℂ 3 * D ℂ 3 + X ℂ 4 * D ℂ 4 - 1} := by
  rfl

/-- Decomposition $\mathcal{I}_{1l} = \mathcal{I}''_l + \mathcal{D}(z_2 \partial_4 +
z_3 \partial_5)$. -/
theorem idealI1N3_eq_sup (l : ℕ) :
    idealI1N3 l = idealIDoublePrimeN3 l ⊔
      Submodule.span (WeylAlgebra ℂ (Fin 6)) {X ℂ 1 * D ℂ 3 + X ℂ 2 * D ℂ 4} := by
  rw [idealI1N3, idealIDoublePrimeN3, ← Submodule.span_union]
  congr 1; ext g
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto

private def mulRightLeftIdeal (R₀ : WeylAlgebra ℂ (Fin 6))
    (L : Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6))) :
    Submodule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6)) where
  carrier := {P | P * R₀ ∈ L}
  zero_mem' := by change 0 * R₀ ∈ L; simp
  add_mem' ha hb := by change (_ + _) * R₀ ∈ L; rw [add_mul]; exact L.add_mem ha hb
  smul_mem' A {P} hP := by change (A * P) * R₀ ∈ L; rw [mul_assoc]; exact L.smul_mem A hP

/-- Right-multiplication inclusions $\mathcal{I}''_l z_4 \subset \mathcal{I}'_l$ and
$\mathcal{I}''_l z_5 \subset \mathcal{I}'_{l+1}$. -/
theorem mul_X3_X4_mem_idealIPrimeN3 (l : ℕ) {P : WeylAlgebra ℂ (Fin 6)}
    (hP : P ∈ idealIDoublePrimeN3 l) :
    P * X ℂ 3 ∈ idealIPrimeN3 l ∧ P * X ℂ 4 ∈ idealIPrimeN3 (l + 1) := by
  have memP (k : ℕ) {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, x6 5, x6 1 * d6 1 - (k : ℂ) • 1, d6 1 ^ (k + 1),
        x6 2 * d6 2 + (k : ℂ) • 1, x6 2 ^ k} : Set _)) :
      g ∈ idealIPrimeN3 k := by
    rw [idealIPrimeN3_def]; exact Submodule.subset_span hg
  have smP (k : ℕ) (a : WeylAlgebra ℂ (Fin 6)) {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, x6 5, x6 1 * d6 1 - (k : ℂ) • 1, d6 1 ^ (k + 1),
        x6 2 * d6 2 + (k : ℂ) • 1, x6 2 ^ k} : Set _)) :
      a * g ∈ idealIPrimeN3 k := (idealIPrimeN3 k).smul_mem a (memP k hg)
  refine ⟨?_, ?_⟩
  · have hsub : idealIDoublePrimeN3 l ≤ mulRightLeftIdeal (x6 3) (idealIPrimeN3 l) := by
      rw [idealIDoublePrimeN3, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change _ * x6 3 ∈ idealIPrimeN3 l
      · rw [D_mul_X_of_ne (by decide)]; exact smP l _ (by simp)
      · rw [X_mul_X 5 3]; exact smP l _ (by simp)
      · rw [show (x6 1 * d6 1 + x6 2 * d6 2) * x6 3 =
            x6 3 * ((x6 1 * d6 1 - (l : ℂ) • 1) + (x6 2 * d6 2 + (l : ℂ) • 1)) by
          rw [add_mul, mul_assoc (x6 1), D_mul_X_of_ne (by decide : (1 : Fin 6) ≠ 3),
            ← mul_assoc (x6 1), X_mul_X 1 3, mul_assoc (x6 3), mul_assoc (x6 2),
            D_mul_X_of_ne (by decide : (2 : Fin 6) ≠ 3), ← mul_assoc (x6 2), X_mul_X 2 3,
            mul_assoc (x6 3), sub_add_add_cancel, mul_add]]
        exact (idealIPrimeN3 l).smul_mem _ ((idealIPrimeN3 l).add_mem (memP l (by simp))
          (memP l (by simp)))
      · rw [show (x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1) * x6 3 =
            x6 3 * (x6 1 * d6 1 - (l : ℂ) • 1) + (x6 3 * x6 3) * d6 3 by
          rw [sub_mul, add_mul, mul_assoc (x6 1), D_mul_X_of_ne (by decide : (1 : Fin 6) ≠ 3),
            ← mul_assoc (x6 1), X_mul_X 1 3, mul_assoc (x6 3), mul_assoc (x6 3) (d6 3),
            D_mul_X_self, mul_add, mul_one, smul_mul_assoc, one_mul, Nat.cast_add, Nat.cast_one,
            add_smul, one_smul, mul_sub, mul_smul_comm, mul_one, mul_assoc]; abel]
        exact (idealIPrimeN3 l).add_mem (smP l _ (by simp)) (smP l _ (by simp))
      · rw [mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 l).add_mem (smP l _ (by simp)) (memP l (by simp))
      · rw [mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 l).add_mem (smP l _ (by simp)) (memP l (by simp))
      · rw [mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP l _ (by simp)
      · rw [mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP l _ (by simp)
      · rw [sq, mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 l).add_mem (smP l _ (by simp)) (memP l (by simp))
      · rw [sq, mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP l _ (by simp)
      · rw [mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP l _ (by simp)
      · rw [show (x6 3 * d6 3 + x6 4 * d6 4 - 1) * x6 3 =
            (x6 3 * x6 3) * d6 3 + (x6 4 * x6 3) * d6 4 by
          rw [sub_mul, add_mul, one_mul, mul_assoc (x6 3), D_mul_X_self, mul_add, mul_one,
            mul_assoc (x6 4), D_mul_X_of_ne (by decide), ← mul_assoc, ← mul_assoc]; abel]
        exact (idealIPrimeN3 l).add_mem (smP l _ (by simp)) (smP l _ (by simp))
    exact hsub hP
  · have hsub : idealIDoublePrimeN3 l ≤ mulRightLeftIdeal (x6 4) (idealIPrimeN3 (l + 1)) := by
      rw [idealIDoublePrimeN3, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change _ * x6 4 ∈ idealIPrimeN3 (l + 1)
      · rw [D_mul_X_of_ne (by decide)]; exact smP _ _ (by simp)
      · rw [X_mul_X 5 4]; exact smP _ _ (by simp)
      · rw [show (x6 1 * d6 1 + x6 2 * d6 2) * x6 4 =
            x6 4 * ((x6 1 * d6 1 - ((l + 1 : ℕ) : ℂ) • 1) +
              (x6 2 * d6 2 + ((l + 1 : ℕ) : ℂ) • 1)) by
          rw [add_mul, mul_assoc (x6 1), D_mul_X_of_ne (by decide : (1 : Fin 6) ≠ 4),
            ← mul_assoc (x6 1), X_mul_X 1 4, mul_assoc (x6 4), mul_assoc (x6 2),
            D_mul_X_of_ne (by decide : (2 : Fin 6) ≠ 4), ← mul_assoc (x6 2), X_mul_X 2 4,
            mul_assoc (x6 4), sub_add_add_cancel, mul_add]]
        exact (idealIPrimeN3 (l + 1)).smul_mem _ ((idealIPrimeN3 (l + 1)).add_mem
          (memP _ (by simp)) (memP _ (by simp)))
      · rw [show (x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1) * x6 4 =
            x6 4 * (x6 1 * d6 1 - ((l + 1 : ℕ) : ℂ) • 1) + (x6 3 * x6 4) * d6 3 by
          rw [add_comm 1 l, sub_mul, add_mul, mul_assoc (x6 1),
            D_mul_X_of_ne (by decide : (1 : Fin 6) ≠ 4), ← mul_assoc (x6 1), X_mul_X 1 4,
            mul_assoc (x6 4), mul_assoc (x6 3), D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 4),
            ← mul_assoc (x6 3), smul_mul_assoc, one_mul, mul_sub, mul_smul_comm, mul_one]; abel]
        exact (idealIPrimeN3 (l + 1)).add_mem (smP _ _ (by simp)) (smP _ _ (by simp))
      · rw [mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP _ _ (by simp)
      · rw [mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP _ _ (by simp)
      · rw [mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 (l + 1)).add_mem (smP _ _ (by simp)) (memP _ (by simp))
      · rw [mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 (l + 1)).add_mem (smP _ _ (by simp)) (memP _ (by simp))
      · rw [sq, mul_assoc, D_mul_X_of_ne (by decide), ← mul_assoc]; exact smP _ _ (by simp)
      · rw [sq, mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 (l + 1)).add_mem (smP _ _ (by simp)) (memP _ (by simp))
      · rw [mul_assoc, D_mul_X_self, mul_add, mul_one, ← mul_assoc]
        exact (idealIPrimeN3 (l + 1)).add_mem (smP _ _ (by simp)) (memP _ (by simp))
      · rw [show (x6 3 * d6 3 + x6 4 * d6 4 - 1) * x6 4 =
            (x6 3 * x6 4) * d6 3 + (x6 4 * x6 4) * d6 4 by
          rw [sub_mul, add_mul, one_mul, mul_assoc (x6 3), D_mul_X_of_ne (by decide),
            mul_assoc (x6 4), D_mul_X_self, mul_add, mul_one, ← mul_assoc, ← mul_assoc]; abel]
        exact (idealIPrimeN3 (l + 1)).add_mem (smP _ _ (by simp)) (smP _ _ (by simp))
    exact hsub hP

/-- Right-multiplication inclusions $\mathcal{I}'_l \partial_4 \subset \mathcal{I}''_l$ and
$\mathcal{I}'_{l+1} \partial_5 \subset \mathcal{I}''_l$. -/
theorem mul_D3_D4_mem_idealIDoublePrimeN3 (l : ℕ) :
    (∀ Q ∈ idealIPrimeN3 l, Q * D ℂ 3 ∈ idealIDoublePrimeN3 l) ∧
      (∀ Q ∈ idealIPrimeN3 (l + 1), Q * D ℂ 4 ∈ idealIDoublePrimeN3 l) := by
  have memDP {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, x6 5, x6 1 * d6 1 + x6 2 * d6 2,
        x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1,
        d6 1 ^ (l + 1) * d6 3, x6 2 ^ l * d6 3, d6 1 ^ (l + 2) * d6 4, x6 2 ^ (l + 1) * d6 4,
        d6 3 ^ 2, d6 4 ^ 2, d6 3 * d6 4, x6 3 * d6 3 + x6 4 * d6 4 - 1} : Set _)) :
      g ∈ idealIDoublePrimeN3 l := Submodule.subset_span hg
  have smDP (a : WeylAlgebra ℂ (Fin 6)) {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, x6 5, x6 1 * d6 1 + x6 2 * d6 2,
        x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1,
        d6 1 ^ (l + 1) * d6 3, x6 2 ^ l * d6 3, d6 1 ^ (l + 2) * d6 4, x6 2 ^ (l + 1) * d6 4,
        d6 3 ^ 2, d6 4 ^ 2, d6 3 * d6 4, x6 3 * d6 3 + x6 4 * d6 4 - 1} : Set _)) :
      a * g ∈ idealIDoublePrimeN3 l := (idealIDoublePrimeN3 l).smul_mem a (memDP hg)
  have hEul3 : (x6 1 * d6 1 - (l : ℂ) • 1) * d6 3 ∈ idealIDoublePrimeN3 l := by
    rw [show (x6 1 * d6 1 - (l : ℂ) • 1) * d6 3 =
        d6 3 * (x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1) - x6 3 * d6 3 ^ 2 by
      rw [mul_sub, mul_add, ← mul_assoc (d6 3), D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 1),
        mul_assoc (x6 1), D_mul_D 3 1, ← mul_assoc (x6 1), ← mul_assoc (d6 3) (x6 3),
        D_mul_X_self, add_mul, one_mul, mul_assoc (x6 3), ← sq, mul_smul_comm, mul_one,
        sub_mul, smul_mul_assoc, one_mul, Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel]
    exact (idealIDoublePrimeN3 l).sub_mem (smDP _ (by simp)) (smDP _ (by simp))
  have hEul4 : (x6 1 * d6 1 - ((l + 1 : ℕ) : ℂ) • 1) * d6 4 ∈ idealIDoublePrimeN3 l := by
    rw [show (x6 1 * d6 1 - ((l + 1 : ℕ) : ℂ) • 1) * d6 4 =
        d6 4 * (x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1) - x6 3 * (d6 3 * d6 4) by
      rw [add_comm l 1, mul_sub, mul_add, ← mul_assoc (d6 4) (x6 1),
        D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 1), mul_assoc (x6 1), D_mul_D 4 1,
        ← mul_assoc (x6 1), ← mul_assoc (d6 4), D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 3),
        mul_assoc (x6 3), D_mul_D 4 3, mul_smul_comm, mul_one, sub_mul, smul_mul_assoc, one_mul]
      abel]
    exact (idealIDoublePrimeN3 l).sub_mem (smDP _ (by simp)) (smDP _ (by simp))
  refine ⟨fun Q hQ ↦ ?_, fun Q hQ ↦ ?_⟩
  · have hsub : idealIPrimeN3 l ≤ mulRightLeftIdeal (d6 3) (idealIDoublePrimeN3 l) := by
      rw [idealIPrimeN3_def, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change _ * d6 3 ∈ idealIDoublePrimeN3 l
      · rw [D_mul_D 0 3]; exact smDP _ (by simp)
      · rw [← sq]; exact memDP (by simp)
      · rw [D_mul_D 4 3]; exact memDP (by simp)
      · rw [← D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 5)]; exact smDP _ (by simp)
      · exact hEul3
      · exact memDP (by simp)
      · rw [show (x6 2 * d6 2 + (l : ℂ) • 1) * d6 3 =
            d6 3 * (x6 1 * d6 1 + x6 2 * d6 2) - (x6 1 * d6 1 - (l : ℂ) • 1) * d6 3 by
          rw [mul_add, ← mul_assoc (d6 3) (x6 1), D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 1),
            mul_assoc (x6 1), D_mul_D 3 1, ← mul_assoc (x6 1), ← mul_assoc (d6 3) (x6 2),
            D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 2), mul_assoc (x6 2), D_mul_D 3 2,
            ← mul_assoc (x6 2), add_mul, sub_mul, smul_mul_assoc, one_mul]; abel]
        exact (idealIDoublePrimeN3 l).sub_mem (smDP _ (by simp)) hEul3
      · exact memDP (by simp)
    exact hsub hQ
  · have hsub : idealIPrimeN3 (l + 1) ≤ mulRightLeftIdeal (d6 4) (idealIDoublePrimeN3 l) := by
      rw [idealIPrimeN3_def, Submodule.span_le]
      rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        change _ * d6 4 ∈ idealIDoublePrimeN3 l
      · rw [D_mul_D 0 4]; exact smDP _ (by simp)
      · exact memDP (by simp)
      · rw [← sq]; exact memDP (by simp)
      · rw [← D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 5)]; exact smDP _ (by simp)
      · exact hEul4
      · exact memDP (by simp)
      · rw [show (x6 2 * d6 2 + ((l + 1 : ℕ) : ℂ) • 1) * d6 4 =
            d6 4 * (x6 1 * d6 1 + x6 2 * d6 2) -
              (x6 1 * d6 1 - ((l + 1 : ℕ) : ℂ) • 1) * d6 4 by
          rw [mul_add, ← mul_assoc (d6 4) (x6 1), D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 1),
            mul_assoc (x6 1), D_mul_D 4 1, ← mul_assoc (x6 1), ← mul_assoc (d6 4) (x6 2),
            D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 2), mul_assoc (x6 2), D_mul_D 4 2,
            ← mul_assoc (x6 2), add_mul, sub_mul, smul_mul_assoc, one_mul]; abel]
        exact (idealIDoublePrimeN3 l).sub_mem (smDP _ (by simp)) hEul4
      · exact memDP (by simp)
    exact hsub hQ

private lemma exists_mod_D3_D4_sq (l : ℕ) (P : WeylAlgebra ℂ (Fin 6)) :
    ∃ Q₁ Q₂ Q₃ : WeylAlgebra ℂ (Fin 6),
      P - (Q₁ * d6 3 + Q₂ * d6 4 + Q₃) ∈ idealIDoublePrimeN3 l := by
  let S : Submodule ℂ (WeylAlgebra ℂ (Fin 6)) :=
    { carrier := {w | ∃ Q₁ Q₂ Q₃, w - (Q₁ * d6 3 + Q₂ * d6 4 + Q₃) ∈ idealIDoublePrimeN3 l}
      zero_mem' := ⟨0, 0, 0, by simp⟩
      add_mem' := fun {u v} ⟨a₁, a₂, a₃, hu⟩ ⟨b₁, b₂, b₃, hv⟩ ↦ ⟨a₁ + b₁, a₂ + b₂, a₃ + b₃, by
        have h := (idealIDoublePrimeN3 l).add_mem hu hv
        rwa [← show (u + v) - ((a₁ + b₁) * d6 3 + (a₂ + b₂) * d6 4 + (a₃ + b₃)) =
          (u - (a₁ * d6 3 + a₂ * d6 4 + a₃)) + (v - (b₁ * d6 3 + b₂ * d6 4 + b₃)) by
            rw [add_mul, add_mul]; abel] at h⟩
      smul_mem' := fun r {u} ⟨a₁, a₂, a₃, hu⟩ ↦ ⟨r • a₁, r • a₂, r • a₃, by
        have h := c_smul_mem_leftIdeal r hu
        rwa [smul_sub, smul_add, smul_add, ← smul_mul_assoc, ← smul_mul_assoc] at h⟩ }
  suffices htop : S = ⊤ by have hP : P ∈ S := htop ▸ Submodule.mem_top; exact hP
  rw [eq_top_iff, ← (universalPbwBasis ℂ (Fin 6)).span_eq, Submodule.span_le]
  rintro w ⟨⟨α, β⟩, rfl⟩
  rw [universalPbwBasis_apply]
  let β' : Fin 6 →₀ ℕ :=
    Finsupp.single 0 (β 0) + Finsupp.single 1 (β 1) + Finsupp.single 2 (β 2) +
      Finsupp.single 5 (β 5)
  have hβ : β = β' + Finsupp.single 3 (β 3) + Finsupp.single 4 (β 4) := by
    ext j; fin_cases j <;> simp [β']
  set Q := XMonomial ℂ α * DMonomial ℂ β'
  change XMonomial ℂ α * DMonomial ℂ β ∈ S
  rw [hβ, DMonomial_add, DMonomial_add, DMonomial_single, DMonomial_single]
  have hassoc : XMonomial ℂ α * (DMonomial ℂ β' * D ℂ 3 ^ β 3 * D ℂ 4 ^ β 4) =
      Q * d6 3 ^ β 3 * d6 4 ^ β 4 := by simp only [Q, d6, mul_assoc]
  rw [hassoc]
  have memDP {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, x6 5, x6 1 * d6 1 + x6 2 * d6 2,
        x6 1 * d6 1 + x6 3 * d6 3 - ((1 + l : ℕ) : ℂ) • 1,
        d6 1 ^ (l + 1) * d6 3, x6 2 ^ l * d6 3, d6 1 ^ (l + 2) * d6 4, x6 2 ^ (l + 1) * d6 4,
        d6 3 ^ 2, d6 4 ^ 2, d6 3 * d6 4, x6 3 * d6 3 + x6 4 * d6 4 - 1} : Set _)) :
      g ∈ idealIDoublePrimeN3 l := Submodule.subset_span hg
  rcases eq_zero_or_pos (β 3) with h30 | h3pos
  · rw [h30, pow_zero, mul_one]
    rcases β 4 with _ | _ | k₄
    · exact ⟨0, 0, Q, by simp⟩
    · exact ⟨0, Q, 0, by simp⟩
    · refine ⟨0, 0, 0, ?_⟩; simp only [zero_mul, add_zero, sub_zero]
      rw [show Q * d6 4 ^ (k₄ + 2) = (Q * d6 4 ^ k₄) * d6 4 ^ 2 by
        rw [pow_add]; simp only [Q, mul_assoc]]
      exact (idealIDoublePrimeN3 l).smul_mem _ (memDP (by simp))
  · rcases eq_zero_or_pos (β 4) with h40 | h4pos
    · rw [h40, pow_zero, mul_one]
      rcases h3eq : β 3 with _ | _ | k₃
      · omega
      · exact ⟨Q, 0, 0, by simp⟩
      · refine ⟨0, 0, 0, ?_⟩; simp only [zero_mul, add_zero, sub_zero]
        rw [show Q * d6 3 ^ (k₃ + 2) = (Q * d6 3 ^ k₃) * d6 3 ^ 2 by
          rw [pow_add]; simp only [Q, mul_assoc]]
        exact (idealIDoublePrimeN3 l).smul_mem _ (memDP (by simp))
    · refine ⟨0, 0, 0, ?_⟩; simp only [zero_mul, add_zero, sub_zero]
      obtain ⟨m₃, hm₃⟩ := Nat.exists_eq_add_of_le' h3pos
      obtain ⟨m₄, hm₄⟩ := Nat.exists_eq_add_of_le' h4pos
      have hc : d6 3 * d6 4 ^ m₄ = d6 4 ^ m₄ * d6 3 := ((commute_D 3 4).pow_right m₄).eq
      rw [show Q * d6 3 ^ β 3 * d6 4 ^ β 4 =
          (Q * d6 3 ^ m₃ * d6 4 ^ m₄) * (d6 3 * d6 4) by
        rw [hm₃, hm₄, pow_succ, pow_succ]
        calc
          Q * (d6 3 ^ m₃ * d6 3) * (d6 4 ^ m₄ * d6 4)
            = Q * d6 3 ^ m₃ * (d6 3 * d6 4 ^ m₄) * d6 4 := by simp only [mul_assoc]
          _ = (Q * d6 3 ^ m₃ * d6 4 ^ m₄) * (d6 3 * d6 4) := by rw [hc]; simp only [mul_assoc]]
      exact (idealIDoublePrimeN3 l).smul_mem _ (memDP (by simp))

private noncomputable def phiRawN3 (l : ℕ) :
    WeylAlgebra ℂ (Fin 6) →ₗ[WeylAlgebra ℂ (Fin 6)]
      moduleMPrimeN3 l × moduleMPrimeN3 (l + 1) where
  toFun P := (Submodule.Quotient.mk (P * x6 3), Submodule.Quotient.mk (P * x6 4))
  map_add' P Q := by simp [add_mul, Submodule.Quotient.mk_add]
  map_smul' A P := by
    simp only [smul_eq_mul, mul_assoc, RingHom.id_apply, Prod.smul_mk,
      ← Submodule.Quotient.mk_smul]

/-- The direct-sum left $\mathcal{D}$-module isomorphism
$\phi : \mathcal{D}/\mathcal{I}''_l \xrightarrow{\sim} \mathcal{M}'_l \oplus \mathcal{M}'_{l+1}$
induced by $P \mapsto (P z_4, P z_5)$. -/
noncomputable def quotientIDoublePrimeEquiv (l : ℕ) :
    (WeylAlgebra ℂ (Fin 6) ⧸ idealIDoublePrimeN3 l) ≃ₗ[WeylAlgebra ℂ (Fin 6)]
      moduleMPrimeN3 l × moduleMPrimeN3 (l + 1) := by
  have memIPrime (k : ℕ) {g : WeylAlgebra ℂ (Fin 6)}
      (hg : g ∈ ({d6 0, d6 3, d6 4, x6 5, x6 1 * d6 1 - (k : ℂ) • 1, d6 1 ^ (k + 1),
        x6 2 * d6 2 + (k : ℂ) • 1, x6 2 ^ k} : Set _)) :
      g ∈ idealIPrimeN3 k := by
    rw [idealIPrimeN3_def]; exact Submodule.subset_span hg
  have hle : idealIDoublePrimeN3 l ≤ LinearMap.ker (phiRawN3 l) := fun P hP ↦ by
    rcases mul_X3_X4_mem_idealIPrimeN3 l hP with ⟨h3, h4⟩
    exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr h3)
      ((Submodule.Quotient.mk_eq_zero _).mpr h4)
  refine LinearEquiv.ofBijective (Submodule.liftQ (idealIDoublePrimeN3 l) (phiRawN3 l) hle)
    ⟨?_, ?_⟩
  · intro x y hxy
    rw [← sub_eq_zero] at hxy ⊢; rw [← map_sub] at hxy
    obtain ⟨P, hP⟩ := Submodule.Quotient.mk_surjective _ (x - y)
    rw [← hP] at hxy ⊢; rw [Submodule.Quotient.mk_eq_zero]
    change phiRawN3 l P = 0 at hxy
    have hP3 : P * x6 3 ∈ idealIPrimeN3 l :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hxy)
    have hP4 : P * x6 4 ∈ idealIPrimeN3 (l + 1) :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hxy)
    obtain ⟨Q₁, Q₂, Q₃, hred⟩ := exists_mod_D3_D4_sq l P
    rcases mul_X3_X4_mem_idealIPrimeN3 l hred with ⟨hm3, hm4⟩
    have hR3 : (Q₁ * d6 3 + Q₂ * d6 4 + Q₃) * x6 3 ∈ idealIPrimeN3 l := by
      have := (idealIPrimeN3 l).sub_mem hP3 hm3; rwa [← sub_mul, sub_sub_cancel] at this
    have hR4 : (Q₁ * d6 3 + Q₂ * d6 4 + Q₃) * x6 4 ∈ idealIPrimeN3 (l + 1) := by
      have := (idealIPrimeN3 (l + 1)).sub_mem hP4 hm4; rwa [← sub_mul, sub_sub_cancel] at this
    have hQ4 : Q₁ + Q₃ * x6 3 ∈ idealIPrimeN3 l := by
      rw [← show (Q₁ * d6 3 + Q₂ * d6 4 + Q₃) * x6 3 -
          (Q₁ * x6 3 * d6 3 + Q₂ * x6 3 * d6 4) = Q₁ + Q₃ * x6 3 by
        rw [add_mul, add_mul, mul_assoc Q₁, D_mul_X_self, mul_add, mul_one, ← mul_assoc Q₁,
          mul_assoc Q₂, D_mul_X_of_ne (by decide), ← mul_assoc Q₂]; abel]
      exact (idealIPrimeN3 l).sub_mem hR3 ((idealIPrimeN3 l).add_mem
        ((idealIPrimeN3 l).smul_mem _ (memIPrime l (by simp)))
        ((idealIPrimeN3 l).smul_mem _ (memIPrime l (by simp))))
    have hQ5 : Q₂ + Q₃ * x6 4 ∈ idealIPrimeN3 (l + 1) := by
      rw [← show (Q₁ * d6 3 + Q₂ * d6 4 + Q₃) * x6 4 -
          (Q₁ * x6 4 * d6 3 + Q₂ * x6 4 * d6 4) = Q₂ + Q₃ * x6 4 by
        rw [add_mul, add_mul, mul_assoc Q₁, D_mul_X_of_ne (by decide), ← mul_assoc Q₁,
          mul_assoc Q₂, D_mul_X_self, mul_add, mul_one, ← mul_assoc Q₂]; abel]
      exact (idealIPrimeN3 (l + 1)).sub_mem hR4 ((idealIPrimeN3 (l + 1)).add_mem
        ((idealIPrimeN3 (l + 1)).smul_mem _ (memIPrime (l + 1) (by simp)))
        ((idealIPrimeN3 (l + 1)).smul_mem _ (memIPrime (l + 1) (by simp))))
    rcases mul_D3_D4_mem_idealIDoublePrimeN3 l with ⟨hd3, hd4⟩
    have hsum : Q₁ * d6 3 + Q₂ * d6 4 + Q₃ ∈ idealIDoublePrimeN3 l := by
      rw [show Q₁ * d6 3 + Q₂ * d6 4 + Q₃ =
          -Q₃ * (x6 3 * d6 3 + x6 4 * d6 4 - 1) +
            (Q₁ + Q₃ * x6 3) * d6 3 + (Q₂ + Q₃ * x6 4) * d6 4 by
        rw [neg_mul, mul_sub, mul_add, mul_one, add_mul, add_mul,
          mul_assoc Q₃ (x6 3), mul_assoc Q₃ (x6 4)]; abel]
      exact (idealIDoublePrimeN3 l).add_mem ((idealIDoublePrimeN3 l).add_mem
        ((idealIDoublePrimeN3 l).smul_mem (-Q₃) (Submodule.subset_span (by simp)))
        (hd3 _ hQ4)) (hd4 _ hQ5)
    have := (idealIDoublePrimeN3 l).add_mem hred hsum
    rwa [sub_add_cancel] at this
  · rintro ⟨y₁, y₂⟩
    obtain ⟨P₁, rfl⟩ := Submodule.Quotient.mk_surjective _ y₁
    obtain ⟨P₂, rfl⟩ := Submodule.Quotient.mk_surjective _ y₂
    refine ⟨Submodule.Quotient.mk (P₁ * d6 3 + P₂ * d6 4), Prod.ext ?_ ?_⟩
    · change Submodule.Quotient.mk ((P₁ * d6 3 + P₂ * d6 4) * x6 3) = Submodule.Quotient.mk P₁
      rw [Submodule.Quotient.eq, show (P₁ * d6 3 + P₂ * d6 4) * x6 3 - P₁ =
          (P₁ * x6 3) * d6 3 + (P₂ * x6 3) * d6 4 by
        rw [add_mul, mul_assoc P₁, D_mul_X_self, mul_add, mul_one, ← mul_assoc P₁,
          mul_assoc P₂, D_mul_X_of_ne (by decide), ← mul_assoc P₂]; abel]
      exact (idealIPrimeN3 l).add_mem
        ((idealIPrimeN3 l).smul_mem _ (memIPrime l (by simp)))
        ((idealIPrimeN3 l).smul_mem _ (memIPrime l (by simp)))
    · change Submodule.Quotient.mk ((P₁ * d6 3 + P₂ * d6 4) * x6 4) = Submodule.Quotient.mk P₂
      rw [Submodule.Quotient.eq, show (P₁ * d6 3 + P₂ * d6 4) * x6 4 - P₂ =
          (P₁ * x6 4) * d6 3 + (P₂ * x6 4) * d6 4 by
        rw [add_mul, mul_assoc P₁, D_mul_X_of_ne (by decide), ← mul_assoc P₁,
          mul_assoc P₂, D_mul_X_self, mul_add, mul_one, ← mul_assoc P₂]; abel]
      exact (idealIPrimeN3 (l + 1)).add_mem
        ((idealIPrimeN3 (l + 1)).smul_mem _ (memIPrime (l + 1) (by simp)))
        ((idealIPrimeN3 (l + 1)).smul_mem _ (memIPrime (l + 1) (by simp)))

@[simp]
theorem quotientIDoublePrimeEquiv_mk (l : ℕ) (P : WeylAlgebra ℂ (Fin 6)) :
    quotientIDoublePrimeEquiv l (Submodule.Quotient.mk P) =
      (Submodule.Quotient.mk (P * X ℂ 3), Submodule.Quotient.mk (P * X ℂ 4)) := by
  rfl

/-! ### Simplicity, holonomicity, and annihilator theorem for $\mathcal{I}_{1l}$ -/

private noncomputable def auxSectionWl : ℕ → moduleBYXN3
  | 0 => 0
  | m + 1 => (x6 1 ^ (m + 1) * d6 2 ^ m) • delta36

private lemma evalBYX_auxSectionWl (m : ℕ) :
    evalBYX (auxSectionWl (m + 1)) =
      MvPolynomial.X (1 : Fin 6) ^ (m + 1) * (-MvPolynomial.X (2 : Fin 6)) ^ m := by
  dsimp [auxSectionWl]
  rw [evalBYX_smul, evalBYX_delta36]
  have hp1 : partialFourier36 (x6 1) = x6 1 := by simp [x6]
  have hp2 : partialFourier36 (d6 2) = -x6 2 := by simp [d6, x6]
  rw [map_mul, map_pow, map_pow, hp1, hp2, mul_smul, D_pow_one_neg_X2_eq, X1_pow_smul_mvPoly]

private lemma D_pow_succ_smul_X_pow_mul (i : Fin 6) (k : ℕ) (g : MvPolynomial (Fin 6) ℂ)
    (hg : MvPolynomial.pderiv i g = 0) :
    (d6 i ^ (k + 1)) • (MvPolynomial.X i ^ k * g) = 0 := by
  induction k with
  | zero => simp [d6, D_smul_mvPolynomial, hg]
  | succ k ih =>
    rw [pow_succ, mul_smul, D_smul_mvPolynomial, MvPolynomial.pderiv_mul, pderiv_X_pow_apply, hg]
    simp only [↓reduceIte, Nat.add_sub_cancel, mul_zero, add_zero, smul_mul_assoc,
      smul_comm (d6 i ^ (k + 1)), ih, smul_zero]

private lemma idealIPrimeN3_smul_auxSectionWl (l : ℕ) {Q : WeylAlgebra ℂ (Fin 6)}
    (hQ : Q ∈ idealIPrimeN3 l) : Q • auxSectionWl l = 0 := by
  rcases l with _ | m
  · simp [auxSectionWl]
  · rw [idealIPrimeN3_def] at hQ
    refine Submodule.span_induction (p := fun u _ ↦ u • auxSectionWl (m + 1) = 0)
      ?_ (zero_smul _ _) (fun _ _ _ _ hx hy ↦ by rw [add_smul, hx, hy, add_zero])
      (fun a _ _ hx ↦ by rw [smul_eq_mul, mul_smul, hx, smul_zero]) hQ
    rintro g (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      apply evalBYX_injective <;> rw [evalBYX_smul, evalBYX_auxSectionWl, evalBYX_zero]
    · simp [D_smul_mvPolynomial, (by decide : ¬((1 : Fin 6) = 0))]
    · simp [D_smul_mvPolynomial, (by decide : ¬((1 : Fin 6) = 3))]
    · simp [D_smul_mvPolynomial, (by decide : ¬((1 : Fin 6) = 4))]
    · simp [D_smul_mvPolynomial, (by decide : ¬((1 : Fin 6) = 5))]
    · have hp : partialFourier36
          (X ℂ 1 * D ℂ 1 - ((m + 1 : ℕ) : ℂ) • (1 : WeylAlgebra ℂ (Fin 6))) =
          x6 1 * d6 1 - ((m + 1 : ℕ) : ℂ) • 1 := by simp [x6, d6]
      rw [hp, sub_smul, mul_smul, smul_one_smul, D_smul_mvPolynomial, X_smul_mvPolynomial,
        MvPolynomial.pderiv_mul, pderiv_X_pow_apply, pderiv_neg_X2_pow]
      simp only [↓reduceIte, (by decide : ¬((1 : Fin 6) = 2)), Nat.add_sub_cancel, mul_zero,
        add_zero, smul_mul_assoc, mul_smul_comm]
      rw [← mul_assoc (MvPolynomial.X 1), ← pow_succ', sub_self]
    · have hp : partialFourier36 (D ℂ (1 : Fin 6) ^ (m + 1 + 1)) = d6 1 ^ (m + 1 + 1) := by
        simp [d6]
      rw [hp]
      refine D_pow_succ_smul_X_pow_mul 1 (m + 1) _ ?_
      rw [pderiv_neg_X2_pow]; simp
    · have hpx : partialFourier36 (x6 2) = d6 2 := by simp [x6, d6]
      have hpd : partialFourier36 (d6 2) = -x6 2 := by simp [x6, d6]
      have hp : partialFourier36
          (x6 2 * d6 2 + ((m + 1 : ℕ) : ℂ) • (1 : WeylAlgebra ℂ (Fin 6))) =
          -(x6 2 * d6 2 - (m : ℂ) • 1) := by
        rw [map_add, map_mul, map_smul, map_one, hpx, hpd, mul_neg, D_mul_X_self,
          Nat.cast_add, Nat.cast_one, add_smul, one_smul]; abel
      change partialFourier36 (x6 2 * d6 2 + ((m + 1 : ℕ) : ℂ) • 1) • _ = 0
      rw [hp, neg_smul, neg_X2_pow_eq_smul, mul_smul_comm ((-1 : ℂ) ^ m),
        smul_comm _ ((-1 : ℂ) ^ m), sub_smul, mul_smul, smul_one_smul, D_smul_mvPolynomial,
        X_smul_mvPolynomial, MvPolynomial.pderiv_mul, pderiv_X_pow_apply, pderiv_X_pow_apply]
      simp only [(by decide : ¬((1 : Fin 6) = 2)), ↓reduceIte, zero_mul, zero_add,
        mul_smul_comm]
      rcases m with _ | k
      · simp
      · simp only [Nat.add_sub_cancel, MvPolynomial.smul_eq_C_mul, pow_succ]; ring
    · have hp : partialFourier36 (X ℂ (2 : Fin 6) ^ (m + 1)) = d6 2 ^ (m + 1) := by simp [d6]
      rw [hp, neg_X2_pow_eq_smul, mul_smul_comm ((-1 : ℂ) ^ m),
        smul_comm (d6 2 ^ (m + 1)), mul_comm (MvPolynomial.X (1 : Fin 6) ^ (m + 1))]
      rw [D_pow_succ_smul_X_pow_mul 2 m (MvPolynomial.X (1 : Fin 6) ^ (m + 1))
        (by rw [pderiv_X_pow_apply 2 1 (m + 1)]; simp), smul_zero]

private lemma sectionTlN3_eq_auxSectionWl (l : ℕ) :
    sectionTlN3 l = x6 4 • auxSectionWl (l + 1) + (l : ℂ) • (x6 3 • auxSectionWl l) := by
  rcases l with _ | m
  · rw [sectionTlN3_zero]
    dsimp [auxSectionWl, x6]
    rw [pow_one, pow_zero, mul_one, smul_zero, smul_zero, add_zero, ← mul_smul, X_mul_X 1 4]
  · rw [sectionTlN3_succ_eq_sum_deriv m]; dsimp [auxSectionWl]
    have hc4 : Commute (x6 4) (x6 1 ^ (m + 2)) := (commute_X 4 1).pow_right (m + 2)
    have hc3 : Commute (x6 3) (x6 1 ^ (m + 1)) := (commute_X 3 1).pow_right (m + 1)
    have hop : X ℂ (1 : Fin 6) ^ (m + 1) *
          (X ℂ 1 * X ℂ 4 * D ℂ 2 ^ (m + 1) + ((m + 1 : ℕ) : ℂ) • (X ℂ 3 * D ℂ 2 ^ m)) =
        x6 4 * (x6 1 ^ (m + 2) * d6 2 ^ (m + 1)) +
          ((m + 1 : ℕ) : ℂ) • (x6 3 * (x6 1 ^ (m + 1) * d6 2 ^ m)) := by
      dsimp [x6, d6]
      rw [mul_add, mul_smul_comm, ← mul_assoc (X ℂ 4), hc4.eq, ← mul_assoc (X ℂ 3), hc3.eq,
        pow_succ (X ℂ 1) (m + 1)]
      simp only [mul_assoc]
    rw [hop, add_smul, mul_smul (x6 4), smul_assoc, mul_smul (x6 3)]

private lemma idealI1N3_le_ker_sectionTlN3 (l : ℕ) :
    idealI1N3 l ≤ LinearMap.ker
      (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) moduleBYXN3 (sectionTlN3 l)) := by
  rw [idealI1N3_eq_sup, sup_le_iff, Submodule.span_singleton_le_iff_mem]
  refine ⟨fun P hP ↦ ?_, ?_⟩
  · change P • sectionTlN3 l = 0
    rw [sectionTlN3_eq_auxSectionWl, smul_add, ← mul_smul, smul_comm P (l : ℂ), ← mul_smul]
    rcases mul_X3_X4_mem_idealIPrimeN3 l hP with ⟨h3, h4⟩
    rw [idealIPrimeN3_smul_auxSectionWl (l + 1) h4, idealIPrimeN3_smul_auxSectionWl l h3,
      smul_zero, add_zero]
  · change (x6 1 * d6 3 + x6 2 * d6 4) • sectionTlN3 l = 0
    rw [sectionTlN3_eq_det_factor l, ← mul_smul]
    set Δ := x6 1 * x6 4 - x6 2 * x6 3
    have hid : (x6 1 * d6 3 + x6 2 * d6 4) * Δ = (x6 1 * Δ) * d6 3 + (x6 2 * Δ) * d6 4 := by
      dsimp [Δ, x6, d6]
      have h1 : D ℂ (3 : Fin 6) * (X ℂ 1 * X ℂ 4 - X ℂ 2 * X ℂ 3) =
          (X ℂ 1 * X ℂ 4 - X ℂ 2 * X ℂ 3) * D ℂ 3 - X ℂ 2 := by
        rw [mul_sub, ← mul_assoc (D ℂ 3) (X ℂ 1), D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 1),
          mul_assoc (X ℂ 1), D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 4), ← mul_assoc (X ℂ 1),
          ← mul_assoc (D ℂ 3) (X ℂ 2), D_mul_X_of_ne (by decide : (3 : Fin 6) ≠ 2),
          mul_assoc (X ℂ 2), D_mul_X_self, mul_add, mul_one, ← mul_assoc (X ℂ 2), sub_mul]; abel
      have h2 : D ℂ (4 : Fin 6) * (X ℂ 1 * X ℂ 4 - X ℂ 2 * X ℂ 3) =
          (X ℂ 1 * X ℂ 4 - X ℂ 2 * X ℂ 3) * D ℂ 4 + X ℂ 1 := by
        rw [mul_sub, ← mul_assoc (D ℂ 4) (X ℂ 1), D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 1),
          mul_assoc (X ℂ 1), D_mul_X_self, mul_add, mul_one, ← mul_assoc (X ℂ 1),
          ← mul_assoc (D ℂ 4) (X ℂ 2), D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 2),
          mul_assoc (X ℂ 2), D_mul_X_of_ne (by decide : (4 : Fin 6) ≠ 3), ← mul_assoc (X ℂ 2),
          sub_mul]; abel
      rw [add_mul, mul_assoc (X ℂ 1), h1, mul_sub, ← mul_assoc (X ℂ 1), mul_assoc (X ℂ 2), h2,
        mul_add, ← mul_assoc (X ℂ 2), X_mul_X 1 2]; abel
    have hc3 : Commute (d6 3) ((x6 1 * d6 2) ^ l) :=
      (Commute.mul_right (commute_D_X_of_ne (by decide)) (commute_D 3 2)).pow_right l
    have hc4 : Commute (d6 4) ((x6 1 * d6 2) ^ l) :=
      (Commute.mul_right (commute_D_X_of_ne (by decide)) (commute_D 4 2)).pow_right l
    have hd_zero (i : Fin 6) (hi : i = 3 ∨ i = 4) : d6 i • delta36 = 0 := by
      rw [delta36_def]
      change Submodule.Quotient.mk (d6 i * 1) = (0 : moduleBYXN3)
      rw [mul_one, Submodule.Quotient.mk_eq_zero, idealJYXN3_def]
      rcases hi with rfl | rfl <;> exact Submodule.subset_span (by simp [d6])
    change ((x6 1 * d6 3 + x6 2 * d6 4) * (Δ * (x6 1 * d6 2) ^ l)) • delta36 = 0
    rw [← mul_assoc, hid, add_mul, mul_assoc (x6 1 * Δ), hc3.eq, mul_assoc (x6 2 * Δ), hc4.eq,
      add_smul, ← mul_assoc (x6 1 * Δ), ← mul_assoc (x6 2 * Δ),
      mul_smul (x6 1 * Δ * (x6 1 * d6 2) ^ l) (d6 3),
      mul_smul (x6 2 * Δ * (x6 1 * d6 2) ^ l) (d6 4),
      hd_zero 3 (Or.inl rfl), hd_zero 4 (Or.inr rfl), smul_zero, smul_zero, add_zero]

/-- The identity operator $1$ does not belong to $\mathcal{I}_{1l}$ for any $l \in \mathbb{N}$. -/
theorem one_notMem_idealI1N3 (l : ℕ) : (1 : WeylAlgebra ℂ (Fin 6)) ∉ idealI1N3 l := by
  intro h1
  have h0 : (1 : WeylAlgebra ℂ (Fin 6)) • sectionTlN3 l = 0 := idealI1N3_le_ker_sectionTlN3 l h1
  rw [one_smul] at h0; exact sectionTlN3_ne_zero l h0

private lemma isCoatom_of_prod_simple {R S₁ S₂ : Type*} [Ring R]
    [AddCommGroup S₁] [Module R S₁] [IsSimpleModule R S₁]
    [AddCommGroup S₂] [Module R S₂] [IsSimpleModule R S₂]
    {K : Submodule R (S₁ × S₂)} (hK0 : K ≠ ⊥) (hKtop : K ≠ ⊤) : IsCoatom K := by
  refine ⟨hKtop, fun L hKL ↦ ?_⟩
  rcases eq_bot_or_eq_top (L.comap (LinearMap.inl R S₁ S₂)) with hL1 | hL1
  · obtain ⟨⟨x₀, y₀⟩, hxyK, hxy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have hy₀ : y₀ ≠ 0 := fun h ↦ hxy0 (Prod.ext (by
      have hx₀ : x₀ ∈ L.comap (LinearMap.inl R S₁ S₂) := by
        simpa [h] using hKL.le hxyK
      rwa [hL1, Submodule.mem_bot] at hx₀) h)
    have hmap : K.map (LinearMap.snd R S₁ S₂) ≠ ⊥ := fun hb ↦ by
      have hy : y₀ ∈ K.map (LinearMap.snd R S₁ S₂) := ⟨(x₀, y₀), hxyK, rfl⟩
      rw [hb, Submodule.mem_bot] at hy; exact hy₀ hy
    have htop2 : K.map (LinearMap.snd R S₁ S₂) = ⊤ := (eq_bot_or_eq_top _).resolve_left hmap
    exfalso; refine hKL.not_ge fun ⟨x, y⟩ hxyL ↦ ?_
    obtain ⟨⟨x', y'⟩, hxy'K, rfl⟩ : y ∈ K.map (LinearMap.snd R S₁ S₂) := htop2 ▸ Submodule.mem_top
    have hdiff : x - x' ∈ L.comap (LinearMap.inl R S₁ S₂) := by
      change (x - x', (0 : S₂)) ∈ L; simpa using L.sub_mem hxyL (hKL.le hxy'K)
    rw [hL1, Submodule.mem_bot, sub_eq_zero] at hdiff; rwa [hdiff]
  · have hinl : ∀ x : S₁, (x, (0 : S₂)) ∈ L := fun x ↦
      show x ∈ L.comap (LinearMap.inl R S₁ S₂) from hL1 ▸ Submodule.mem_top
    rcases eq_bot_or_eq_top (L.comap (LinearMap.inr R S₁ S₂)) with hL2 | hL2
    · exfalso
      have hy0 : ∀ x y, (x, y) ∈ L → y = 0 := fun x y hL ↦ by
        have hy : y ∈ L.comap (LinearMap.inr R S₁ S₂) := by
          change ((0 : S₁), y) ∈ L; simpa using L.sub_mem hL (hinl x)
        rwa [hL2, Submodule.mem_bot] at hy
      obtain ⟨⟨x₀, y₀⟩, hxyK, hxy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
      have hy₀0 : y₀ = 0 := hy0 x₀ y₀ (hKL.le hxyK); subst hy₀0
      have hx₀ : x₀ ≠ 0 := fun hx ↦ hxy0 (Prod.ext hx rfl)
      have hK1_ne : K.comap (LinearMap.inl R S₁ S₂) ≠ ⊥ := fun hb ↦ by
        have hx : x₀ ∈ K.comap (LinearMap.inl R S₁ S₂) := hxyK
        rw [hb, Submodule.mem_bot] at hx; exact hx₀ hx
      have hK1_top : K.comap (LinearMap.inl R S₁ S₂) = ⊤ :=
        (eq_bot_or_eq_top _).resolve_left hK1_ne
      refine hKL.not_ge fun ⟨x, y⟩ hL ↦ ?_
      rw [hy0 x y hL]
      exact show x ∈ K.comap (LinearMap.inl R S₁ S₂) from hK1_top ▸ Submodule.mem_top
    · refine eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ ?_
      have hinr : ((0 : S₁), y) ∈ L :=
        show y ∈ L.comap (LinearMap.inr R S₁ S₂) from hL2 ▸ Submodule.mem_top
      simpa using L.add_mem (hinl x) hinr

private lemma isCoatom_idealI1N3 (l : ℕ) : IsCoatom (idealI1N3 l) := by
  rcases l with _ | m
  · have heq : idealI1N3 0 = idealIDoublePrimeN3 0 := by
      rw [idealI1N3_eq_sup, sup_eq_left, Submodule.span_singleton_le_iff_mem]
      have hD3 : x6 2 ^ 0 * d6 3 ∈ idealIDoublePrimeN3 0 := by
        rw [idealIDoublePrimeN3]; exact Submodule.subset_span (by simp [x6, d6])
      rw [pow_zero, one_mul] at hD3
      have hX2D4 : x6 2 ^ (0 + 1) * d6 4 ∈ idealIDoublePrimeN3 0 := by
        rw [idealIDoublePrimeN3]; exact Submodule.subset_span (by simp [x6, d6])
      rw [zero_add, pow_one] at hX2D4
      exact (idealIDoublePrimeN3 0).add_mem ((idealIDoublePrimeN3 0).smul_mem (x6 1) hD3) hX2D4
    rw [heq]
    have e0 : (WeylAlgebra ℂ (Fin 6) ⧸ idealIDoublePrimeN3 0) ≃ₗ[WeylAlgebra ℂ (Fin 6)]
        moduleMPrimeN3 1 :=
      (quotientIDoublePrimeEquiv 0).trans
        { toFun := Prod.snd
          invFun := fun y ↦ (0, y)
          left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subsingleton.elim _ _) rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact isSimpleModule_iff_isCoatom.mp (e0.isSimpleModule_iff.mpr inferInstance)
  · let e := quotientIDoublePrimeEquiv (m + 1)
    let ψ := e.toLinearMap.comp (Submodule.mkQ (idealIDoublePrimeN3 (m + 1)))
    have hψ_surj : Function.Surjective ψ := e.surjective.comp (Submodule.mkQ_surjective _)
    have hker : LinearMap.ker ψ = idealIDoublePrimeN3 (m + 1) := by
      ext P
      simp only [ψ, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        LinearEquiv.coe_coe, map_eq_zero_iff e e.injective, Submodule.Quotient.mk_eq_zero]
    have hle : LinearMap.ker ψ ≤ idealI1N3 (m + 1) := by
      rw [hker, idealI1N3_eq_sup]; exact le_sup_left
    have hcomap : ((idealI1N3 (m + 1)).map ψ).comap ψ = idealI1N3 (m + 1) := by
      rw [Submodule.comap_map_eq, sup_eq_left.mpr hle]
    rw [← hcomap, Submodule.isCoatom_comap_iff hψ_surj]
    refine isCoatom_of_prod_simple (fun hb ↦ ?_) (fun ht ↦ ?_)
    · let g₅ := x6 1 * d6 3 + x6 2 * d6 4
      have hg₅ : ψ g₅ ∈ (idealI1N3 (m + 1)).map ψ :=
        ⟨g₅, by rw [idealI1N3_eq_sup]; exact Submodule.mem_sup_right (Submodule.subset_span rfl),
          rfl⟩
      rw [hb, Submodule.mem_bot] at hg₅
      have hf0 : (ψ g₅).1 = 0 := congrArg Prod.fst hg₅
      change (e (Submodule.Quotient.mk g₅)).1 = 0 at hf0
      rw [quotientIDoublePrimeEquiv_mk, Submodule.Quotient.mk_eq_zero] at hf0
      have hX1 : x6 1 ∈ idealIPrimeN3 (m + 1) := by
        have hd : (x6 1 * x6 3) * d6 3 + (x6 2 * x6 3) * d6 4 ∈ idealIPrimeN3 (m + 1) := by
          rw [idealIPrimeN3_def]
          exact Submodule.add_mem _
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
            (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        have hsub := (idealIPrimeN3 (m + 1)).sub_mem hf0 hd
        rwa [show g₅ * X ℂ 3 - ((x6 1 * x6 3) * d6 3 + (x6 2 * x6 3) * d6 4) = x6 1 by
          dsimp [g₅, x6, d6]
          rw [add_mul, mul_assoc (X ℂ 1), D_mul_X_self, mul_add, mul_one, ← mul_assoc (X ℂ 1),
            mul_assoc (X ℂ 2), D_mul_X_of_ne (by decide), ← mul_assoc (X ℂ 2)]; abel] at hsub
      exact X1_notMem_idealIPrimeN3_succ m hX1
    · have htop : idealI1N3 (m + 1) = ⊤ := by rw [← hcomap, ht, Submodule.comap_top]
      exact one_notMem_idealI1N3 (m + 1) (htop ▸ Submodule.mem_top)

/-- For every $l \in \mathbb{N}$, $\mathcal{M}_{1l} = W_{\mathrm{Fin}\,6}(\mathbb{C}) /
\mathcal{I}_{1l}$ is a simple left $W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
noncomputable scoped instance instIsSimpleModuleM1N3 (l : ℕ) :
    IsSimpleModule (WeylAlgebra ℂ (Fin 6)) (WeylAlgebra ℂ (Fin 6) ⧸ idealI1N3 l) :=
  isSimpleModule_iff_isCoatom.mpr (isCoatom_idealI1N3 l)

/-- Kernel form of the annihilator equality:
$\ker(P \mapsto P \cdot T_l) = \mathcal{I}_{1l}$ for all $l \in \mathbb{N}$. -/
theorem ker_toSpanSingleton_sectionTlN3 (l : ℕ) :
    LinearMap.ker
        (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) moduleBYXN3 (sectionTlN3 l)) =
      idealI1N3 l := by
  set K := LinearMap.ker
    (LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) moduleBYXN3 (sectionTlN3 l))
  have hle : idealI1N3 l ≤ K := idealI1N3_le_ker_sectionTlN3 l
  have hKtop : K ≠ ⊤ := fun ht ↦ by
    have h1 : (1 : WeylAlgebra ℂ (Fin 6)) ∈ K := ht ▸ Submodule.mem_top
    change (1 : WeylAlgebra ℂ (Fin 6)) • sectionTlN3 l = 0 at h1
    rw [one_smul] at h1; exact sectionTlN3_ne_zero l h1
  by_contra hne
  exact hKtop ((isCoatom_idealI1N3 l).2 K (lt_of_le_of_ne hle (Ne.symm hne)))

/-- The annihilator ideal of $T_l \in \mathcal{B}_{Y|X}$ in $W_{\mathrm{Fin}\,6}(\mathbb{C})$ is
$\mathcal{I}_{1l}$ for every $l \in \mathbb{N}$. -/
theorem annihilator_sectionTlN3 (l : ℕ) :
    {P : WeylAlgebra ℂ (Fin 6) | P • sectionTlN3 l = 0} = idealI1N3 l := by
  ext P; exact SetLike.ext_iff.mp (ker_toSpanSingleton_sectionTlN3 l) P

/-- Left $\mathcal{D}$-module isomorphism
$W_{\mathrm{Fin}\,6}(\mathbb{C}) / \mathcal{I}_{1l} \xrightarrow{\sim} \mathcal{B}_{Y|X}$ sending
$[P] \mapsto P \cdot T_l$. -/
noncomputable def moduleM1N3EquivBYX (l : ℕ) :
    (WeylAlgebra ℂ (Fin 6) ⧸ idealI1N3 l) ≃ₗ[WeylAlgebra ℂ (Fin 6)] moduleBYXN3 := by
  let ev := LinearMap.toSpanSingleton (WeylAlgebra ℂ (Fin 6)) moduleBYXN3 (sectionTlN3 l)
  have hne : LinearMap.range ev ≠ ⊥ := fun hb ↦ by
    have h1 : sectionTlN3 l ∈ LinearMap.range ev := ⟨1, by simp [ev]⟩
    rw [hb, Submodule.mem_bot] at h1; exact sectionTlN3_ne_zero l h1
  exact (Submodule.quotEquivOfEq (idealI1N3 l) _
    (ker_toSpanSingleton_sectionTlN3 l).symm).trans
    (ev.quotKerEquivOfSurjective
      (LinearMap.range_eq_top.mp ((eq_bot_or_eq_top (LinearMap.range ev)).resolve_left hne)))

@[simp]
theorem moduleM1N3EquivBYX_mk (l : ℕ) (P : WeylAlgebra ℂ (Fin 6)) :
    moduleM1N3EquivBYX l (Submodule.Quotient.mk P) = P • sectionTlN3 l := by
  rfl

/-- For every $l \in \mathbb{N}$, $\mathcal{M}_{1l} = W_{\mathrm{Fin}\,6}(\mathbb{C}) /
\mathcal{I}_{1l}$ is a holonomic left $W_{\mathrm{Fin}\,6}(\mathbb{C})$-module. -/
theorem isHolonomic_moduleM1N3 (l : ℕ) :
    WeylAlgebra.IsHolonomic ℂ (Fin 6) (WeylAlgebra ℂ (Fin 6) ⧸ idealI1N3 l) :=
  isHolonomic_moduleBYXN3.of_surjective (moduleM1N3EquivBYX l).symm.surjective

end Papers.arxiv_2402_17340
