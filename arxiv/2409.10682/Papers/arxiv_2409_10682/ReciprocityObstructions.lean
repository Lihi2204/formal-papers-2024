module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Kontorovich, Xin Zhang, "On the
   Local–Global Conjecture for Combinatorial Period Lengths of Closed Billiards on the Regular
   Pentagon", arXiv:2409.10682, https://arxiv.org/abs/2409.10682, DOI:
   https://doi.org/10.1093/imrn/rnaf227. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Papers.arxiv_2409_10682.BilinearSieve

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocity Obstructions to Local–Global Principles in Thin Orbits

Formalization of Section `sec:recip` of Kontorovich and Zhang, *On the Local–Global Conjecture for
Combinatorial Period Lengths of Closed Billiards on the Regular Pentagon* (`arXiv:2409.10682`):
the semigroup $\Lambda = \langle A_4, B_4 \rangle^+ \subseteq \mathrm{SL}_2(\mathbb{Z})$, the
quadratic-reciprocity Jacobi-symbol invariant on the orbit $\Lambda \cdot (3, 5)^t$, the resulting
local–global failures for linear forms on $\Lambda$ and for ternary cubics linear in each variable,
and counterexamples with sharp repaired statements for two formula discrepancies in the source.

## Main declarations

* `genA4`, `genB4`, `genA4_coe`, `genB4_coe`, `genA4_pow`, `genB4_pow`, `lambdaSemigroup`,
  `lambdaOrbitVec`: the generators $A_4 = \bigl(\begin{smallmatrix} 1 & 4 \\ 0 & 1
  \end{smallmatrix}\bigr)$ and $B_4 = \bigl(\begin{smallmatrix} 1 & 0 \\ 4 & 1
  \end{smallmatrix}\bigr)$, the semigroup $\Lambda$, and its orbit on $(3, 5)^t$.
* `lambdaOrbitVec_invariants`, `jacobiSym_lambdaOrbitVec`, `not_isSquare_lambdaOrbitVec_zero`,
  `not_isSquare_lambdaOrbitVec_one`: positivity, mod-$4$ invariants, Jacobi symbols $-1$ in both
  orientations, and square-freeness of both coordinates along the orbit.
* `IsSetAdmissible`: congruence admissibility modulo every $q \ge 1$.
* `paperLocGlobForm`, `erratum2_first_coord_mod_four`,
  `erratum2_first_coord_squares_locally_obstructed`, `erratum2_first_coord_quadratic`: verification
  that the first coordinate $(1, 0) \cdot \gamma \cdot (3, 5)^t$ is always $\equiv 3 \pmod 4$,
  excluding all squares locally modulo $4$, and evaluates on $B_4^x A_4^y$ to $20 y + 3$.
* `locGlobForm`, `locGlobImage`, `locGlobForm_genB4_genA4`, `isSetAdmissible_locGlobImage_iff`,
  `isSetAdmissible_locGlobImage_sq_of_odd`, `locGlobImage_misses_squares`,
  `locGlobImage_missed_admissible_le`, `tendsto_locGlobImage_admissible_density`,
  `infinite_locGlob_failures`: repaired local–global failure theorem for the second coordinate
  $(0, 1) \cdot \gamma \cdot (3, 5)^t$, including the $O(X / (\log X)^{1/8})$ missed-admissible
  bound and density-one limit in $\{n \equiv 1 \pmod 4\}$.
* `paperCubicFail`, `erratum3_paperCubicFail_hits_square`,
  `erratum3_paperCubicFail_eq_base_one_one`: counterexample showing that the displayed polynomial
  $64 x y z + 16 x y + 4 x + 4 z + 1$ corresponds to base vector $(1, 1)^t$ and attains $13^2$ at
  $(1, 2, 1)$.
* `cubicFail`, `locGlobForm_genB4_genA4_genB4`, `cubicFailImage`,
  `cubicFailImage_subset_locGlobImage`, `cubicFailImage_misses_squares`, `cubicFail_slice_one`,
  `isSetAdmissible_cubicFailImage_iff`, `cubicFailImage_missed_admissible_le`,
  `tendsto_cubicFailImage_admissible_density`, `infinite_cubicFail_failures`: repaired ternary
  cubic $192 x y z + 80 x y + 12 x + 12 z + 5$, its admissible set $\{n \equiv 1 \pmod 4\}$, its
  $O(X / (\log X)^{1/32})$ missed-admissible bound and density-one limit, and its infinitely many
  local–global failures.

## Source correspondence

Corresponds to `arXiv:2409.10682` (`Submit.tex`):
* `\label{eq:gL}`, `\label{lem:gL}` (`Submit.tex:120–122, 528–550`): `genA4`, `genB4`,
  `lambdaSemigroup`, `lambdaOrbitVec`, `lambdaOrbitVec_invariants`, `jacobiSym_lambdaOrbitVec`,
  `not_isSquare_lambdaOrbitVec_zero`, `not_isSquare_lambdaOrbitVec_one`.
* `\label{thm:locGlobFail}` (`Submit.tex:118–133, 553–569`): `erratum2_*` (counterexample to the
  displayed $(1, 0)$ row vector) and `locGlobForm`, `locGlobImage`, `locGlobForm_genB4_genA4`,
  `isSetAdmissible_locGlobImage_iff`, `locGlobImage_misses_squares`,
  `locGlobImage_missed_admissible_le`, `tendsto_locGlobImage_admissible_density`,
  `infinite_locGlob_failures` (repaired statement using $(0, 1)$).
* `\label{cor:cubicFail}` (`Submit.tex:573–578`): `erratum3_*` (counterexample to the displayed
  expanded polynomial) and `cubicFail`, `locGlobForm_genB4_genA4_genB4`, `cubicFailImage`,
  `cubicFailImage_misses_squares`, `isSetAdmissible_cubicFailImage_iff`,
  `cubicFailImage_missed_admissible_le`, `tendsto_cubicFailImage_admissible_density`,
  `infinite_cubicFail_failures` (repaired expansion).

## Formalization Notes

Two formula discrepancies in Section `sec:recip` of `arXiv:2409.10682` (`Submit.tex`) are
documented with compiling counterexamples and repaired statements:
1. In `\label{thm:locGlobFail}` (`Submit.tex:125, 556, 565`), the linear form is written with row
   vector $(1, 0)$ instead of $(0, 1)$. For $(1, 0)$, every orbit entry satisfies
   $(1, 0) \cdot \gamma \cdot (3, 5)^t \equiv 3 \pmod 4$, so squares are already excluded modulo
   $4$, and $(1, 0) \cdot B_4^x A_4^y \cdot (3, 5)^t = 20 y + 3$ rather than $4(20 x y + 3 x) + 5$.
   Using $(0, 1)$ yields $4(20 x y + 3 x) + 5$, admissible set $\{n \equiv 1 \pmod 4\}$, and the
   stated local–global failure at all odd squares.
2. In `\label{cor:cubicFail}` (`Submit.tex:576`), the displayed expansion
   $64 x y z + 16 x y + 4 x + 4 z + 1$ matches base vector $(1, 1)^t$ rather than $(3, 5)^t$ and
   attains $169 = 13^2$ at $(x, y, z) = (1, 2, 1)$. Expanding
   $(0, 1) \cdot B_4^x A_4^y B_4^z \cdot (3, 5)^t$ gives $192 x y z + 80 x y + 12 x + 12 z + 5$,
   which has admissible set $\{n \equiv 1 \pmod 4\}$, density-one representation, and no squares.
-/

@[expose] public section

namespace Papers.arxiv_2409_10682

open scoped Matrix

/-! ### Section 1: The semigroup `Λ` and the Jacobi-symbol orbit invariant -/

/-- Upper-triangular unipotent generator $A_4 = \bigl(\begin{smallmatrix} 1 & 4 \\ 0 & 1
\end{smallmatrix}\bigr)$ in $\mathrm{SL}_2(\mathbb{Z})$. -/
def genA4 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 4], ![0, 1]], by simp [Matrix.det_fin_two]⟩

/-- Lower-triangular unipotent generator $B_4 = \bigl(\begin{smallmatrix} 1 & 0 \\ 4 & 1
\end{smallmatrix}\bigr)$ in $\mathrm{SL}_2(\mathbb{Z})$. -/
def genB4 : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨Matrix.of ![![1, 0], ![4, 1]], by simp [Matrix.det_fin_two]⟩

/-- Matrix entries of `genA4`. -/
@[simp]
theorem genA4_coe :
    (genA4 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 4], ![0, 1]] := rfl

/-- Matrix entries of `genB4`. -/
@[simp]
theorem genB4_coe :
    (genB4 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![4, 1]] := rfl

/-- Explicit power formula $A_4^y = \bigl(\begin{smallmatrix} 1 & 4y \\ 0 & 1
\end{smallmatrix}\bigr)$ for all $y \in \mathbb{N}$. -/
theorem genA4_pow (y : ℕ) :
    ((genA4 ^ y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 4 * (y : ℤ)], ![0, 1]] := by
  induction y with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ y ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, genA4_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Explicit power formula $B_4^x = \bigl(\begin{smallmatrix} 1 & 0 \\ 4x & 1
\end{smallmatrix}\bigr)$ for all $x \in \mathbb{N}$. -/
theorem genB4_pow (x : ℕ) :
    ((genB4 ^ x : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 0], ![4 * (x : ℤ), 1]] := by
  induction x with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ x ih =>
    rw [pow_succ, Matrix.SpecialLinearGroup.coe_mul, ih, genB4_coe]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- The submonoid $\Lambda = \langle A_4, B_4 \rangle^+ \subseteq \mathrm{SL}_2(\mathbb{Z})$. -/
def lambdaSemigroup : Submonoid (Matrix.SpecialLinearGroup (Fin 2) ℤ) :=
  Submonoid.closure {genA4, genB4}

/-- Orbit vector $\gamma \cdot (3, 5)^t \in \mathbb{Z}^2$ for
$\gamma \in \mathrm{SL}_2(\mathbb{Z})$. -/
def lambdaOrbitVec (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Fin 2 → ℤ :=
  γ.1 *ᵥ ![3, 5]

private lemma genA4_mem_lambdaSemigroup : genA4 ∈ lambdaSemigroup :=
  Submonoid.subset_closure (Set.mem_insert genA4 {genB4})

private lemma genB4_mem_lambdaSemigroup : genB4 ∈ lambdaSemigroup :=
  Submonoid.subset_closure (Set.mem_insert_of_mem genA4 (Set.mem_singleton genB4))

private lemma jacobiSym_five_three : jacobiSym 5 3 = -1 := by
  have hmod : (5 : ℤ) % (3 : ℕ) = (2 : ℤ) % (3 : ℕ) := by decide
  rw [jacobiSym.mod_left' hmod, jacobiSym.at_two (by decide : Odd 3),
    ZMod.χ₈_nat_eq_if_mod_eight]
  decide

private lemma jacobiSym_three_five : jacobiSym 3 5 = -1 := by
  have hqr := jacobiSym.quadratic_reciprocity_one_mod_four'
    (by decide : Odd 3) (by decide : 5 % 4 = 1)
  simpa [jacobiSym_five_three] using hqr

private def OrbitInv (a b : ℤ) : Prop :=
  0 < a ∧ 0 < b ∧ a % 4 = 3 ∧ b % 4 = 1 ∧
    jacobiSym a b.toNat = -1 ∧ jacobiSym b a.toNat = -1

private lemma orbitInv_base : OrbitInv 3 5 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · simpa using jacobiSym_three_five
  · simpa using jacobiSym_five_three

private lemma orbitInv_step_A4 {a b : ℤ} (h : OrbitInv a b) : OrbitInv (a + 4 * b) b := by
  rcases h with ⟨ha0, hb0, ha4, hb4, hjab, _⟩
  have ha'0 : 0 < a + 4 * b := by omega
  have ha'4 : (a + 4 * b) % 4 = 3 := by omega
  have hb_cast : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb0.le
  have ha'_cast : ((a + 4 * b).toNat : ℤ) = a + 4 * b := Int.toNat_of_nonneg ha'0.le
  have hmod : (a + 4 * b) % (b.toNat : ℤ) = a % (b.toNat : ℤ) := by
    rw [hb_cast, mul_comm 4 b, Int.add_mul_emod_self_left]
  have hj1 : jacobiSym (a + 4 * b) b.toNat = -1 := by
    rw [jacobiSym.mod_left' hmod, hjab]
  have hb_mod4 : b.toNat % 4 = 1 := by omega
  have ha'_odd : Odd (a + 4 * b).toNat := Nat.odd_iff.mpr (by omega)
  have hj2 : jacobiSym b (a + 4 * b).toNat = -1 := by
    have hqr := jacobiSym.quadratic_reciprocity_one_mod_four hb_mod4 ha'_odd
    rw [hb_cast, ha'_cast] at hqr
    rw [hqr, hj1]
  exact ⟨ha'0, hb0, ha'4, hb4, hj1, hj2⟩

private lemma orbitInv_step_B4 {a b : ℤ} (h : OrbitInv a b) : OrbitInv a (4 * a + b) := by
  rcases h with ⟨ha0, hb0, ha4, hb4, _, hjba⟩
  have hb'0 : 0 < 4 * a + b := by omega
  have hb'4 : (4 * a + b) % 4 = 1 := by omega
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha0.le
  have hb'_cast : ((4 * a + b).toNat : ℤ) = 4 * a + b := Int.toNat_of_nonneg hb'0.le
  have hmod : (4 * a + b) % (a.toNat : ℤ) = b % (a.toNat : ℤ) := by
    rw [ha_cast, add_comm, mul_comm 4 a, Int.add_mul_emod_self_left]
  have hj2 : jacobiSym (4 * a + b) a.toNat = -1 := by
    rw [jacobiSym.mod_left' hmod, hjba]
  have ha_odd : Odd a.toNat := Nat.odd_iff.mpr (by omega)
  have hb'_mod4 : (4 * a + b).toNat % 4 = 1 := by omega
  have hj1 : jacobiSym a (4 * a + b).toNat = -1 := by
    have hqr := jacobiSym.quadratic_reciprocity_one_mod_four' ha_odd hb'_mod4
    rw [ha_cast, hb'_cast] at hqr
    rw [hqr, hj2]
  exact ⟨ha0, hb'0, ha4, hb'4, hj1, hj2⟩

private lemma orbitInv_preserved {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ lambdaSemigroup) :
    ∀ v : Fin 2 → ℤ, OrbitInv (v 0) (v 1) → OrbitInv ((γ.1 *ᵥ v) 0) ((γ.1 *ᵥ v) 1) := by
  induction hγ using Submonoid.closure_induction with
  | mem g hg =>
    intro v hv
    rcases hg with rfl | rfl
    · have h0 : (genA4.1 *ᵥ v) 0 = v 0 + 4 * v 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (genA4.1 *ᵥ v) 1 = v 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
      exact orbitInv_step_A4 hv
    · have h0 : (genB4.1 *ᵥ v) 0 = v 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      have h1 : (genB4.1 *ᵥ v) 1 = 4 * v 0 + v 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [h0, h1]
      exact orbitInv_step_B4 hv
  | one =>
    intro v hv
    simpa using hv
  | mul x y _ _ ihx ihy =>
    intro v hv
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec]
    exact ihx (y.1 *ᵥ v) (ihy v hv)

/-- Positivity, modulo-$4$ congruence, and Jacobi-symbol invariants along the orbit
$\Lambda \cdot (3, 5)^t$: every $\gamma \in \Lambda$ yields $(a, b)^t = \gamma \cdot (3, 5)^t$
with $a, b > 0$, $a \equiv 3 \pmod 4$, $b \equiv 1 \pmod 4$, and
$\left(\frac{a}{b}\right) = \left(\frac{b}{a}\right) = -1$. -/
theorem lambdaOrbitVec_invariants {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ lambdaSemigroup) :
    0 < lambdaOrbitVec γ 0 ∧ 0 < lambdaOrbitVec γ 1 ∧
      lambdaOrbitVec γ 0 % 4 = 3 ∧ lambdaOrbitVec γ 1 % 4 = 1 ∧
      jacobiSym (lambdaOrbitVec γ 0) (lambdaOrbitVec γ 1).toNat = -1 ∧
      jacobiSym (lambdaOrbitVec γ 1) (lambdaOrbitVec γ 0).toNat = -1 :=
  orbitInv_preserved hγ ![3, 5] orbitInv_base

/-- Every vector $(a, b)^t \in \Lambda \cdot (3, 5)^t$ satisfies
$\left(\frac{a}{b}\right) = -1$ and $\left(\frac{b}{a}\right) = -1$. -/
theorem jacobiSym_lambdaOrbitVec {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ lambdaSemigroup) :
    jacobiSym (lambdaOrbitVec γ 0) (lambdaOrbitVec γ 1).toNat = -1 ∧
      jacobiSym (lambdaOrbitVec γ 1) (lambdaOrbitVec γ 0).toNat = -1 := by
  rcases lambdaOrbitVec_invariants hγ with ⟨_, _, _, _, h1, h2⟩
  exact ⟨h1, h2⟩

private lemma not_isSquare_of_jacobiSym_eq_neg_one {x : ℤ} {m : ℕ} (h : jacobiSym x m = -1) :
    ¬ IsSquare x := by
  rintro ⟨k, rfl⟩
  rw [jacobiSym.mul_left] at h
  have hnn : 0 ≤ jacobiSym k m * jacobiSym k m := mul_self_nonneg _
  omega

/-- The first coordinate of any vector in $\Lambda \cdot (3, 5)^t$ is never a perfect square. -/
theorem not_isSquare_lambdaOrbitVec_zero {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ lambdaSemigroup) : ¬ IsSquare (lambdaOrbitVec γ 0) :=
  not_isSquare_of_jacobiSym_eq_neg_one (jacobiSym_lambdaOrbitVec hγ).1

/-- The second coordinate of any vector in $\Lambda \cdot (3, 5)^t$ is never a perfect square. -/
theorem not_isSquare_lambdaOrbitVec_one {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ lambdaSemigroup) : ¬ IsSquare (lambdaOrbitVec γ 1) :=
  not_isSquare_of_jacobiSym_eq_neg_one (jacobiSym_lambdaOrbitVec hγ).2

/-! ### Section 2: Congruence admissibility and quantitative density-one helpers -/

/-- Congruence admissibility of an integer $n$ with respect to a subset $S \subseteq \mathbb{Z}$:
$n$ is represented by an element of $S$ modulo every modulus $q \ge 1$. -/
def IsSetAdmissible (S : Set ℤ) (n : ℤ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ s ∈ S, s ≡ n [ZMOD (q : ℤ)]

private lemma ncard_missed_mod_le_of_bilinear_subset {S : Set ℤ} {m s₀ A B : ℕ}
    (hm : 1 ≤ m) (hA : 1 ≤ A) (C : ℕ) (hAB : Nat.Coprime A B)
    (hsub : ∀ x y : ℕ, 1 ≤ x → 1 ≤ y →
      (m : ℤ) * (bilinearForm A B C x y : ℤ) + (s₀ : ℤ) ∈ S) :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % m = s₀ % m ∧ (n : ℤ) ∉ S} : ℕ) : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (A.totient : ℝ)) := by
  obtain ⟨K₀, hK₀, hmiss⟩ := bilinearMissedCount_le hA C hAB
  refine ⟨K₀ + (s₀ : ℝ), by positivity, fun X hX ↦ ?_⟩
  let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % m = s₀ % m ∧ (n : ℤ) ∉ S}
  let T₁ : Finset ℕ := Finset.Icc 1 s₀
  let M : Finset ℕ := (Finset.Icc 1 ⌊X⌋₊).filter (fun k ↦ ¬ IsBilinearPosRep A B C k)
  let T₂ : Finset ℕ := M.image (fun k ↦ m * k + s₀)
  have hE_sub : E ⊆ ((T₁ ∪ T₂ : Finset ℕ) : Set ℕ) := by
    intro n hn
    rcases hn with ⟨hn1, hnX, hmod, hnS⟩
    rw [Finset.mem_coe, Finset.mem_union]
    by_cases hle : n ≤ s₀
    · exact Or.inl (Finset.mem_Icc.mpr ⟨hn1, hle⟩)
    · right
      have h1 : m * (n / m) + n % m = n := Nat.div_add_mod n m
      have h2 : m * (s₀ / m) + s₀ % m = s₀ := Nat.div_add_mod s₀ m
      have hlt_div : s₀ / m < n / m :=
        lt_of_mul_lt_mul_left (by omega : m * (s₀ / m) < m * (n / m)) (Nat.zero_le m)
      let k : ℕ := n / m - s₀ / m
      have hk1 : 1 ≤ k := by dsimp [k]; omega
      have hnk : m * k + s₀ = n := by
        have hmul : m * k + m * (s₀ / m) = m * (n / m) := by
          dsimp [k]
          rw [← Nat.mul_add, Nat.sub_add_cancel hlt_div.le]
        omega
      have hk_le : k ≤ ⌊X⌋₊ := by
        have hkm : k ≤ m * k := Nat.le_mul_of_pos_left k hm
        exact (by omega : k ≤ n).trans (Nat.le_floor hnX)
      have hnot : ¬ IsBilinearPosRep A B C k := by
        rintro ⟨x, y, hx1, hy1, hxy⟩
        have hmem : (m : ℤ) * (bilinearForm A B C x y : ℤ) + (s₀ : ℤ) ∈ S := hsub x y hx1 hy1
        have heq : (m : ℤ) * (bilinearForm A B C x y : ℤ) + (s₀ : ℤ) = (n : ℤ) := by
          rw [hxy, ← hnk]
          push_cast
          ring
        exact hnS (heq ▸ hmem)
      exact Finset.mem_image.mpr
        ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le⟩, hnot⟩, hnk⟩
  have hcard_nat : E.ncard ≤ s₀ + bilinearMissedCount A B C X := by
    calc
      E.ncard ≤ ((T₁ ∪ T₂ : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard hE_sub (Finset.finite_toSet _)
      _ = (T₁ ∪ T₂).card := Set.ncard_coe_finset _
      _ ≤ T₁.card + T₂.card := Finset.card_union_le T₁ T₂
      _ ≤ s₀ + M.card := Nat.add_le_add (by simp [T₁]) Finset.card_image_le
      _ = s₀ + bilinearMissedCount A B C X := by rw [bilinearMissedCount_def]
  have hXpos : 0 < X := by linarith
  have hlog_ge1 : 1 ≤ Real.log X := by
    simpa [Real.log_exp] using
      Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hX)
  have hlog_pos : 0 < Real.log X := by linarith
  have hlog_le_X : Real.log X ≤ X := by linarith [Real.log_le_sub_one_of_pos hXpos]
  let α : ℝ := 1 / (A.totient : ℝ)
  have htot_ge1 : (1 : ℝ) ≤ (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have hα_le1 : α ≤ 1 := div_le_one_of_le₀ htot_ge1 (by linarith)
  have hrpow_pos : 0 < (Real.log X) ^ α := Real.rpow_pos_of_pos hlog_pos α
  have hrpow_le_log : (Real.log X) ^ α ≤ Real.log X := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hlog_ge1 hα_le1
  have hrpow_le_X : (Real.log X) ^ α ≤ X := hrpow_le_log.trans hlog_le_X
  have hone_le : 1 ≤ X / (Real.log X) ^ α := (one_le_div hrpow_pos).mpr hrpow_le_X
  have hs₀_le : (s₀ : ℝ) ≤ (s₀ : ℝ) * X / (Real.log X) ^ α := by
    have hmul := mul_le_mul_of_nonneg_left hone_le (Nat.cast_nonneg s₀)
    linarith [show (s₀ : ℝ) * (X / (Real.log X) ^ α) = (s₀ : ℝ) * X / (Real.log X) ^ α by ring]
  have hcard_R : (E.ncard : ℝ) ≤ (s₀ : ℝ) + (bilinearMissedCount A B C X : ℝ) := by
    exact_mod_cast hcard_nat
  have hmissX := hmiss X hX
  linarith [show (K₀ + (s₀ : ℝ)) * X / (Real.log X) ^ α =
    K₀ * X / (Real.log X) ^ α + (s₀ : ℝ) * X / (Real.log X) ^ α by ring]

private lemma tendsto_density_one_of_ncard_missed_mod_four_le {S : Set ℤ} {α : ℝ} (hα : 0 < α)
    (hbound : ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧ (n : ℤ) ∉ S} : ℕ) : ℝ) ≤
        K * X / (Real.log X) ^ α) :
    Filter.Tendsto
      (fun X : ℝ ↦
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧ (n : ℤ) ∈ S} : ℕ) : ℝ) /
          ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1} : ℕ) : ℝ))
      Filter.atTop (nhds 1) := by
  obtain ⟨K, hK, hmiss⟩ := hbound
  have hlim : Filter.Tendsto (fun X : ℝ ↦ 8 * K / (Real.log X) ^ α) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp Real.tendsto_log_atTop)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim)
  refine Filter.eventually_atTop.mpr ⟨3, fun X hX ↦ ?_⟩
  let A : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1}
  let R : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧ (n : ℤ) ∈ S}
  let E : Set ℕ := {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧ (n : ℤ) ∉ S}
  have hA_fin : A.Finite := (Finset.finite_toSet (Finset.Icc 1 ⌊X⌋₊)).subset fun n hn ↦
    Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hn.1, Nat.le_floor hn.2.1⟩)
  have hR_fin : R.Finite := hA_fin.subset fun _ hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1⟩
  have hE_fin : E.Finite := hA_fin.subset fun _ hn ↦ ⟨hn.1, hn.2.1, hn.2.2.1⟩
  have hdisj : Disjoint R E := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2.2.2 h1.2.2.2
  have hunion : R ∪ E = A := by
    ext n
    simp only [Set.mem_union, Set.mem_ofPred_eq, R, E, A]
    tauto
  have hsum_nat : R.ncard + E.ncard = A.ncard := by
    rw [← Set.ncard_union_eq hdisj hR_fin hE_fin, hunion]
  have hsum : (R.ncard : ℝ) + (E.ncard : ℝ) = (A.ncard : ℝ) := by exact_mod_cast hsum_nat
  let N : ℕ := (⌊X⌋₊ + 3) / 4
  have hN_le_A : N ≤ A.ncard := by
    let f : ℕ → ℕ := fun k ↦ 4 * k + 1
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦ by dsimp [f] at h; omega
    have hXpos : 0 < X := by linarith
    have hsub : (((Finset.range N).image f : Finset ℕ) : Set ℕ) ⊆ A := by
      intro n hn
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hn) with ⟨k, hk, rfl⟩
      have hk_lt : k < N := Finset.mem_range.mp hk
      have hle_fl : 4 * k + 1 ≤ ⌊X⌋₊ := by dsimp [N] at hk_lt; omega
      have hle_X : ((4 * k + 1 : ℕ) : ℝ) ≤ X :=
        (by exact_mod_cast hle_fl : ((4 * k + 1 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans
          (Nat.floor_le hXpos.le)
      exact ⟨by dsimp [f]; omega, hle_X, by dsimp [f]; omega⟩
    calc
      N = (Finset.range N).card := (Finset.card_range N).symm
      _ = ((Finset.range N).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
      _ = (((Finset.range N).image f : Finset ℕ) : Set ℕ).ncard := (Set.ncard_coe_finset _).symm
      _ ≤ A.ncard := Set.ncard_le_ncard hsub hA_fin
  have hA_ge : X / 8 ≤ (A.ncard : ℝ) := by
    have h4N : ⌊X⌋₊ ≤ 4 * N := by dsimp [N]; omega
    have h4N_R : (⌊X⌋₊ : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast h4N
    have hfl_gt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have hN_le_AR : (N : ℝ) ≤ (A.ncard : ℝ) := by exact_mod_cast hN_le_A
    linarith
  have hXpos : 0 < X := by linarith
  have hApos : 0 < (A.ncard : ℝ) := by linarith
  have hlog_pos : 0 < Real.log X :=
    lt_of_lt_of_le zero_lt_one (by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_three.le.trans hX))
  have hrpow_pos : 0 < (Real.log X) ^ α := Real.rpow_pos_of_pos hlog_pos α
  have hdiff : (R.ncard : ℝ) / (A.ncard : ℝ) - 1 = -((E.ncard : ℝ) / (A.ncard : ℝ)) := by
    field_simp [hApos.ne']
    linarith
  rw [Real.norm_eq_abs, hdiff, abs_neg, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hApos.le)]
  calc
    (E.ncard : ℝ) / (A.ncard : ℝ) ≤ (K * X / (Real.log X) ^ α) / (X / 8) :=
      div_le_div₀ (by positivity) (hmiss X hX) (by positivity) hA_ge
    _ = 8 * K / (Real.log X) ^ α := by field_simp [hXpos.ne', hrpow_pos.ne']

private lemma infinite_odd_sq_failures {S : Set ℤ}
    (hadm : ∀ n : ℤ, IsSetAdmissible S n ↔ n ≡ 1 [ZMOD 4])
    (hsq : ∀ s ∈ S, ¬ IsSquare s) :
    Set.Infinite {n : ℤ | IsSetAdmissible S n ∧ n ∉ S} := by
  let f : ℕ → ℤ := fun k ↦ (2 * (k : ℤ) + 1) ^ 2
  have hf_inj : Function.Injective f := fun k₁ k₂ hEq ↦ by
    dsimp [f] at hEq
    have h1 : (2 * (k₁ : ℤ) + 1) - (2 * (k₂ : ℤ) + 1) = 0 := by nlinarith
    exact_mod_cast (by omega : (k₁ : ℤ) = (k₂ : ℤ))
  have hsub : Set.range f ⊆ {n : ℤ | IsSetAdmissible S n ∧ n ∉ S} := by
    rintro _ ⟨k, rfl⟩
    refine ⟨(hadm _).mpr ?_, fun hmem ↦ hsq _ hmem ⟨2 * (k : ℤ) + 1, by dsimp [f]; ring⟩⟩
    change (2 * (k : ℤ) + 1) ^ 2 % 4 = 1 % 4
    have hring : (2 * (k : ℤ) + 1) ^ 2 = 1 + 4 * ((k : ℤ) ^ 2 + (k : ℤ)) := by ring
    rw [hring, Int.add_mul_emod_self_left]
  exact (Set.infinite_range_of_injective hf_inj).mono hsub

/-! ### Section 3: Local–global failure for linear forms on `Λ` and Erratum 2 -/

/-- The linear form $(1, 0) \cdot \gamma \cdot (3, 5)^t$ as displayed in the source statement. -/
def paperLocGlobForm (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  lambdaOrbitVec γ 0

/-- Every value of $(1, 0) \cdot \gamma \cdot (3, 5)^t$ for $\gamma \in \Lambda$ is congruent to
$3 \pmod 4$. -/
theorem erratum2_first_coord_mod_four {γ : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hγ : γ ∈ lambdaSemigroup) : paperLocGlobForm γ % 4 = 3 :=
  (lambdaOrbitVec_invariants hγ).2.2.1

/-- For the first-coordinate form $(1, 0) \cdot \gamma \cdot (3, 5)^t$, no integer square $k^2$ is
congruence-admissible (squares are already locally obstructed modulo $4$). -/
theorem erratum2_first_coord_squares_locally_obstructed (k : ℤ) :
    ¬ IsSetAdmissible (paperLocGlobForm '' (lambdaSemigroup : Set _)) (k ^ 2) := by
  intro hadm
  obtain ⟨s, ⟨γ, hγ, rfl⟩, hmod⟩ := hadm 4 (by norm_num)
  have h3 : paperLocGlobForm γ % 4 = 3 := erratum2_first_coord_mod_four hγ
  have hk3 : k ^ 2 % 4 = 3 := by
    have hEq : paperLocGlobForm γ % 4 = k ^ 2 % 4 := hmod
    omega
  have hsq : k ^ 2 % 4 = (k % 4) ^ 2 % 4 := by
    simp [sq, Int.mul_emod]
  have h0 : 0 ≤ k % 4 := Int.emod_nonneg k (by norm_num)
  have h4 : k % 4 < 4 := Int.emod_lt_of_pos k (by norm_num)
  have hcases : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hcases with h | h | h | h <;> rw [h] at hsq <;> norm_num at hsq <;> omega

/-- Exact evaluation of the first-coordinate form on $B_4^x A_4^y$:
$(1, 0) \cdot B_4^x A_4^y \cdot (3, 5)^t = 20 y + 3$ (independent of $x$, rather than
$4(20 x y + 3 x) + 5$). -/
theorem erratum2_first_coord_quadratic (x y : ℕ) :
    paperLocGlobForm (genB4 ^ x * genA4 ^ y) = 20 * (y : ℤ) + 3 := by
  simp only [paperLocGlobForm, lambdaOrbitVec, Matrix.SpecialLinearGroup.coe_mul, genB4_pow,
    genA4_pow, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- The repaired linear form $(0, 1) \cdot \gamma \cdot (3, 5)^t$ on $\Lambda$. -/
def locGlobForm (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : ℤ :=
  lambdaOrbitVec γ 1

/-- The orbit image $\mathcal{L}(\Lambda) = \{(0, 1) \cdot \gamma \cdot (3, 5)^t :
\gamma \in \Lambda\} \subseteq \mathbb{Z}$. -/
def locGlobImage : Set ℤ :=
  locGlobForm '' (lambdaSemigroup : Set _)

/-- Exact quadratic identity for the second-coordinate form on $B_4^x A_4^y$:
$(0, 1) \cdot B_4^x A_4^y \cdot (3, 5)^t = 4 (20 x y + 3 x) + 5$. -/
theorem locGlobForm_genB4_genA4 (x y : ℕ) :
    locGlobForm (genB4 ^ x * genA4 ^ y) = 4 * (bilinearForm 20 3 0 x y : ℤ) + 5 := by
  simp only [locGlobForm, lambdaOrbitVec, Matrix.SpecialLinearGroup.coe_mul, genB4_pow, genA4_pow,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, bilinearForm_def]
  push_cast
  ring

private lemma locGlobImage_contains_bilinear (x y : ℕ) :
    (4 : ℤ) * (bilinearForm 20 3 0 x y : ℤ) + 5 ∈ locGlobImage := by
  refine ⟨genB4 ^ x * genA4 ^ y, ?_, locGlobForm_genB4_genA4 x y⟩
  exact lambdaSemigroup.mul_mem (lambdaSemigroup.pow_mem genB4_mem_lambdaSemigroup x)
    (lambdaSemigroup.pow_mem genA4_mem_lambdaSemigroup y)

/-- Exact characterization of the congruence-admissible integers for `locGlobImage`:
an integer $n$ is admissible if and only if $n \equiv 1 \pmod 4$. -/
theorem isSetAdmissible_locGlobImage_iff (n : ℤ) :
    IsSetAdmissible locGlobImage n ↔ n ≡ 1 [ZMOD 4] := by
  constructor
  · intro hadm
    obtain ⟨s, ⟨γ, hγ, rfl⟩, hmod⟩ := hadm 4 (by norm_num)
    have h1 : locGlobForm γ % 4 = 1 := (lambdaOrbitVec_invariants hγ).2.2.2.1
    change n % 4 = 1 % 4
    have hEq : locGlobForm γ % 4 = n % 4 := hmod
    omega
  · intro hn q hq
    exact modEq_of_bilinear_subset (m := 4) (r := 1) (s₀ := 5) (A := 20) (B := 3)
      (by norm_num) 0 (by decide)
      (fun x y _ _ ↦ locGlobImage_contains_bilinear x y) (by decide) hn hq

/-- Every square of an odd integer is congruence-admissible for `locGlobImage`. -/
theorem isSetAdmissible_locGlobImage_sq_of_odd {k : ℤ} (hk : Odd k) :
    IsSetAdmissible locGlobImage (k ^ 2) := by
  rw [isSetAdmissible_locGlobImage_iff]
  rcases hk with ⟨m, rfl⟩
  change (2 * m + 1) ^ 2 % 4 = 1 % 4
  have hring : (2 * m + 1) ^ 2 = 1 + 4 * (m ^ 2 + m) := by ring
  rw [hring, Int.add_mul_emod_self_left]

/-- The image `locGlobImage` contains no perfect squares. -/
theorem locGlobImage_misses_squares {s : ℤ} (hs : s ∈ locGlobImage) : ¬ IsSquare s := by
  rcases hs with ⟨γ, hγ, rfl⟩
  exact not_isSquare_lambdaOrbitVec_one hγ

/-- Quantitative density-one upper bound for `locGlobImage`: the number of positive integers
$n \le X$ with $n \equiv 1 \pmod 4$ missed by `locGlobImage` is $O(X / (\log X)^{1/8})$. -/
theorem locGlobImage_missed_admissible_le :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧
          (n : ℤ) ∉ locGlobImage} : ℕ) : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (8 : ℝ)) := by
  have htot : (Nat.totient 20 : ℝ) = 8 := by norm_num [show Nat.totient 20 = 8 by decide]
  simpa [htot] using ncard_missed_mod_le_of_bilinear_subset (S := locGlobImage) (m := 4) (s₀ := 5)
    (A := 20) (B := 3) (by norm_num) (by norm_num) 0 (by decide)
    (fun x y _ _ ↦ locGlobImage_contains_bilinear x y)

/-- Density-one limit for `locGlobImage`: the proportion of positive admissible integers
$n \le X$ ($n \equiv 1 \pmod 4$) represented in `locGlobImage` tends to $1$ as $X \to \infty$. -/
theorem tendsto_locGlobImage_admissible_density :
    Filter.Tendsto
      (fun X : ℝ ↦
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧
            (n : ℤ) ∈ locGlobImage} : ℕ) : ℝ) /
          ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1} : ℕ) : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_density_one_of_ncard_missed_mod_four_le (by norm_num : (0 : ℝ) < 1 / 8)
    locGlobImage_missed_admissible_le

/-- `locGlobImage` has infinitely many local–global failures (including all odd squares). -/
theorem infinite_locGlob_failures :
    Set.Infinite {n : ℤ | IsSetAdmissible locGlobImage n ∧ n ∉ locGlobImage} :=
  infinite_odd_sq_failures isSetAdmissible_locGlobImage_iff
    (fun _ hs ↦ locGlobImage_misses_squares hs)

/-! ### Section 4: Local–global failure for a ternary cubic and Erratum 3 -/

/-- The ternary cubic $64 x y z + 16 x y + 4 x + 4 z + 1$ as displayed in the source corollary. -/
def paperCubicFail (x y z : ℕ) : ℕ :=
  64 * x * y * z + 16 * x * y + 4 * x + 4 * z + 1

/-- Counterexample to square-exclusion for `paperCubicFail`: at positive inputs
$(x, y, z) = (1, 2, 1)$, it evaluates to $169 = 13^2$. -/
theorem erratum3_paperCubicFail_hits_square :
    paperCubicFail 1 2 1 = 13 ^ 2 ∧ IsSquare (paperCubicFail 1 2 1) :=
  ⟨by norm_num [paperCubicFail], 13, by norm_num [paperCubicFail]⟩

/-- The displayed polynomial `paperCubicFail` is the expansion of
$(0, 1) \cdot B_4^x A_4^y B_4^z \cdot (1, 1)^t$ (base vector $(1, 1)^t$ rather than $(3, 5)^t$). -/
theorem erratum3_paperCubicFail_eq_base_one_one (x y z : ℕ) :
    ((genB4 ^ x * genA4 ^ y * genB4 ^ z : Matrix.SpecialLinearGroup (Fin 2) ℤ).1 *ᵥ ![1, 1]) 1 =
      (paperCubicFail x y z : ℤ) := by
  simp only [paperCubicFail, Matrix.SpecialLinearGroup.coe_mul, genB4_pow, genA4_pow,
    Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-- The repaired ternary cubic $F(x, y, z) = 192 x y z + 80 x y + 12 x + 12 z + 5$, linear in
each variable with nonnegative coefficients. -/
def cubicFail (x y z : ℕ) : ℕ :=
  192 * x * y * z + 80 * x * y + 12 * x + 12 * z + 5

/-- Exact matrix identity for the repaired ternary cubic:
$(0, 1) \cdot B_4^x A_4^y B_4^z \cdot (3, 5)^t = 192 x y z + 80 x y + 12 x + 12 z + 5$. -/
theorem locGlobForm_genB4_genA4_genB4 (x y z : ℕ) :
    locGlobForm (genB4 ^ x * genA4 ^ y * genB4 ^ z) = (cubicFail x y z : ℤ) := by
  simp only [locGlobForm, lambdaOrbitVec, cubicFail, Matrix.SpecialLinearGroup.coe_mul, genB4_pow,
    genA4_pow, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  push_cast
  ring

/-- Image of the repaired ternary cubic `cubicFail` on positive integer inputs $x, y, z \ge 1$. -/
def cubicFailImage : Set ℤ :=
  {n : ℤ | ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧ (cubicFail x y z : ℤ) = n}

/-- Every value in `cubicFailImage` lies in the semigroup orbit image `locGlobImage`. -/
theorem cubicFailImage_subset_locGlobImage : cubicFailImage ⊆ locGlobImage := by
  rintro n ⟨x, y, z, _, _, _, rfl⟩
  refine ⟨genB4 ^ x * genA4 ^ y * genB4 ^ z, ?_, locGlobForm_genB4_genA4_genB4 x y z⟩
  exact lambdaSemigroup.mul_mem
    (lambdaSemigroup.mul_mem
      (lambdaSemigroup.pow_mem genB4_mem_lambdaSemigroup x)
      (lambdaSemigroup.pow_mem genA4_mem_lambdaSemigroup y))
    (lambdaSemigroup.pow_mem genB4_mem_lambdaSemigroup z)

/-- The ternary cubic image `cubicFailImage` misses all perfect squares. -/
theorem cubicFailImage_misses_squares {s : ℤ} (hs : s ∈ cubicFailImage) : ¬ IsSquare s :=
  locGlobImage_misses_squares (cubicFailImage_subset_locGlobImage hs)

/-- The $z = 1$ slice of `cubicFail` is $4 (68 x y + 3 x) + 17$. -/
theorem cubicFail_slice_one (x y : ℕ) :
    cubicFail x y 1 = 4 * bilinearForm 68 3 0 x y + 17 := by
  rw [cubicFail, bilinearForm_def]
  ring

private lemma cubicFailImage_contains_bilinear (x y : ℕ) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    (4 : ℤ) * (bilinearForm 68 3 0 x y : ℤ) + 17 ∈ cubicFailImage := by
  refine ⟨x, y, 1, hx, hy, le_rfl, ?_⟩
  rw [cubicFail_slice_one]
  push_cast
  ring

/-- Exact characterization of the congruence-admissible integers for `cubicFailImage`:
an integer $n$ is admissible if and only if $n \equiv 1 \pmod 4$. -/
theorem isSetAdmissible_cubicFailImage_iff (n : ℤ) :
    IsSetAdmissible cubicFailImage n ↔ n ≡ 1 [ZMOD 4] := by
  constructor
  · intro hadm
    obtain ⟨s, hs, hmod⟩ := hadm 4 (by norm_num)
    obtain ⟨γ, hγ, rfl⟩ := cubicFailImage_subset_locGlobImage hs
    have h1 : locGlobForm γ % 4 = 1 := (lambdaOrbitVec_invariants hγ).2.2.2.1
    change n % 4 = 1 % 4
    have hEq : locGlobForm γ % 4 = n % 4 := hmod
    omega
  · intro hn q hq
    exact modEq_of_bilinear_subset (m := 4) (r := 1) (s₀ := 17) (A := 68) (B := 3)
      (by norm_num) 0 (by decide) cubicFailImage_contains_bilinear (by decide) hn hq

/-- Quantitative density-one upper bound for `cubicFailImage`: the number of positive integers
$n \le X$ with $n \equiv 1 \pmod 4$ missed by `cubicFailImage` is $O(X / (\log X)^{1/32})$. -/
theorem cubicFailImage_missed_admissible_le :
    ∃ K > 0, ∀ X : ℝ, 3 ≤ X →
      ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧
          (n : ℤ) ∉ cubicFailImage} : ℕ) : ℝ) ≤
        K * X / (Real.log X) ^ (1 / (32 : ℝ)) := by
  have htot : (Nat.totient 68 : ℝ) = 32 := by norm_num [show Nat.totient 68 = 32 by decide]
  simpa [htot] using ncard_missed_mod_le_of_bilinear_subset (S := cubicFailImage) (m := 4)
    (s₀ := 17) (A := 68) (B := 3) (by norm_num) (by norm_num) 0 (by decide)
    cubicFailImage_contains_bilinear

/-- Density-one limit for `cubicFailImage`: the proportion of positive admissible integers
$n \le X$ ($n \equiv 1 \pmod 4$) represented in `cubicFailImage` tends to $1$ as $X \to \infty$. -/
theorem tendsto_cubicFailImage_admissible_density :
    Filter.Tendsto
      (fun X : ℝ ↦
        ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1 ∧
            (n : ℤ) ∈ cubicFailImage} : ℕ) : ℝ) /
          ((Set.ncard {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 4 = 1} : ℕ) : ℝ))
      Filter.atTop (nhds 1) :=
  tendsto_density_one_of_ncard_missed_mod_four_le (by norm_num : (0 : ℝ) < 1 / 32)
    cubicFailImage_missed_admissible_le

/-- `cubicFailImage` has infinitely many local–global failures (including all odd squares). -/
theorem infinite_cubicFail_failures :
    Set.Infinite {n : ℤ | IsSetAdmissible cubicFailImage n ∧ n ∉ cubicFailImage} :=
  infinite_odd_sq_failures isSetAdmissible_cubicFailImage_iff
    (fun _ hs ↦ cubicFailImage_misses_squares hs)

end Papers.arxiv_2409_10682
