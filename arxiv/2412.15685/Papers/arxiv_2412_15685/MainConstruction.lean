module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "Shiftable
   Heffter spaces", arXiv:2412.15685, https://arxiv.org/abs/2412.15685v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.BlockDesign.HeffterArray
public import Mathlib.Data.Set.Finite.Basic
public import Papers.arxiv_2412_15685.Defs
public import Papers.arxiv_2412_15685.PandiagonalMagic
public import Papers.arxiv_2412_15685.RecursiveConstruction

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Direct and Recursive Constructions of Degree-Three Shiftable Heffter Spaces

Direct construction of shiftable $(n^2, n; 3)$ Heffter spaces from Margossian magic squares of
every positive doubly-even order $4 \mid n$, worked $4 \times 4$ and $8 \times 8$ shifted
Margossian examples, the square shiftable Heffter array specialization, the $(mn, n; 3)$
resolvable space construction for $1 \le n \le m$, the combined $(16\ell^2 m n, 4\ell n; 3)$
existence theorem, and the infinite non-prime-power family of $(v, k; 3)$ Heffter spaces from
Marco Buratti and Anita Pasotti, *Shiftable Heffter Spaces* (`arXiv:2412.15685v1`), verified
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_15685.magicFlipPred`, `Papers.arxiv_2412_15685.shiftedSquare`,
  `Papers.arxiv_2412_15685.shiftedMargossianSquare`: entry-flip mask subtracting $n^2 + 1$
  on half of the cells of a Margossian magic square, together with conjugate invariance
  (`magicFlipPred_conjugateIdx`), entry injectivity (`injective_uncurry_shiftedSquare`), and
  the integer half-set property (`isIntHalfSet_matrixEntries_shiftedSquare`).
- `Papers.arxiv_2412_15685.isShiftableHeffterSpace_shiftedSquare_of_eight_dvd`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_shiftedSquare_leftDiags_of_eight_dvd`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_shiftedSquare_of_mod_eight_eq_four`:
  shiftable $(n^2, n; 3)$ Heffter spaces from any Margossian magic square of order $n$ when
  $8 \mid n$ and when $n \equiv 4 \pmod 8$.
- `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_mul_self_of_four_dvd`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_sq_of_four_dvd`: existence of a
  shiftable $(n^2, n; 3)$ Heffter space for every positive integer $n \equiv 0 \pmod 4$.
- `Papers.arxiv_2412_15685.exampleMPrime4`, `Papers.arxiv_2412_15685.exampleMPrime8`:
  explicit $4 \times 4$ and $8 \times 8$ shifted Margossian arrays yielding shiftable
  $(16, 4; 3)$ and $(64, 8; 3)$ Heffter spaces.
- `Papers.arxiv_2412_15685.isShiftableHeffterArray_shiftedSquare`,
  `Papers.arxiv_2412_15685.isShiftableHeffterArray_shiftedMargossianSquare`: square shiftable
  integer Heffter array $H(n; n)$ obtained from `shiftedMargossianSquare n` for $4 \mid n$.
- `Papers.arxiv_2412_15685.exists_isResolvableSpace_mul_three`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_sixteen_mul`: existence of an
  $(mn, n; 3)$ resolvable space for $1 \le n \le m$ and a shiftable
  $(16\ell^2 m n, 4\ell n; 3)$ Heffter space for positive $\ell, m, n$ with $n \le m$.
- `Papers.arxiv_2412_15685.exists_shiftable_three_and_not_isPrimePow`,
  `Papers.arxiv_2412_15685.infinite_not_isPrimePow_exists_isShiftableHeffterSpace_three`,
  `Papers.arxiv_2412_15685.infinite_not_isPrimePow_exists_isHeffterSpace_three`: infinitely
  many parameters $v$ where $2v + 1$ is not a prime power and both shiftable integer and
  $\mathbb{Z}_{2v+1}$ degree-$3$ Heffter spaces exist.

## Source correspondence

- `main.tex` (`arXiv:2412.15685v1`):
  - Lines 252–253: infinite family of $(16\ell^2, 4\ell; 3)$ Heffter spaces with $2v + 1$ not a
    prime power when $3 \nmid \ell$ (`exists_shiftable_three_and_not_isPrimePow`,
    `infinite_not_isPrimePow_exists_isShiftableHeffterSpace_three`,
    `infinite_not_isPrimePow_exists_isHeffterSpace_three`).
  - Lines 567–642 (Theorem 3.5): `magicFlipPred`, `shiftedSquare`, `shiftedMargossianSquare`,
    `isShiftableHeffterSpace_shiftedSquare_of_eight_dvd`,
    `isShiftableHeffterSpace_shiftedSquare_of_mod_eight_eq_four`,
    `exists_isShiftableHeffterSpace_sq_of_four_dvd`.
  - Lines 646–655 (Example 3.6): `exampleMPrime4`,
    `shiftedMargossianSquare_four_eq_exampleMPrime4`, `isShiftableHeffterSpace_exampleMPrime4`.
  - Lines 657–670 (Example 3.7): `exampleMPrime8`,
    `shiftedMargossianSquare_eight_eq_exampleMPrime8`, `isShiftableHeffterSpace_exampleMPrime8`.
  - Lines 674–679 (Remark 3.8): `isShiftableHeffterArray_shiftedMargossianSquare`.
  - Line 681: $(mn, n; 3)$ resolvable space exercise (`exists_isResolvableSpace_mul_three`).
  - Lines 684–686 (Theorem 3.9): `exists_isShiftableHeffterSpace_sixteen_mul`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2412_15685

open Finset BlockDesign

/-! ### Arithmetic, Parity, and Involution Helpers -/

private lemma div_eq_of_eq_mul_add {x q b r : ℕ} (hr : r < q) (hx : x = q * b + r) :
    x / q = b := by
  have hq : 0 < q := by omega
  rw [hx, Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, zero_add]

private lemma mod_eq_of_eq_mul_add {x q b r : ℕ} (hr : r < q) (hx : x = q * b + r) :
    x % q = r := by
  rw [hx, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

private lemma even_mod_of_even {x m : ℕ} (hx : Even x) (hm : Even m) : Even (x % m) := by
  rcases hx with ⟨a, ha⟩
  rcases hm with ⟨b, hb⟩
  have hdiv := Nat.div_add_mod x m
  have hmul : Even (m * (x / m)) := ⟨b * (x / m), by rw [hb]; ring⟩
  rcases hmul with ⟨c, hc⟩
  exact ⟨a - c, by omega⟩

private lemma beq_one_eq_mod_two_beq_one {x : ℕ} (hx : x ≤ 2) :
    (x == 1) = (x % 2 == 1) := by
  have hx3 : x = 0 ∨ x = 1 ∨ x = 2 := by omega
  rcases hx3 with rfl | rfl | rfl <;> rfl

private lemma mod_two_beq_one_not {u v : ℕ} (h : (u + v) % 2 = 1) :
    (u % 2 == 1) = !(v % 2 == 1) := by
  have hu : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hv : v % 2 = 0 ∨ v % 2 = 1 := by omega
  rcases hu with hu | hu <;> rcases hv with hv | hv <;> simp_all <;> omega

private lemma div_mod_two_add_quarter {q x : ℕ} (hq : 0 < q) (hx : x < 4 * q) :
    (((x + q) % (4 * q)) / q) % 2 = 1 - (x / q) % 2 := by
  let b := x / q
  let r := x % q
  have hr : r < q := Nat.mod_lt x hq
  have hx_eq : x = q * b + r := (Nat.div_add_mod x q).symm
  have hb4 : b < 4 := by
    by_contra hge
    have := Nat.mul_le_mul_left q (show 4 ≤ b by omega)
    omega
  by_cases hb3 : b < 3
  · have hlt : x + q < 4 * q := by
      have : q * (b + 1) ≤ q * 3 := Nat.mul_le_mul_left q (by omega)
      linarith
    have hmod : (x + q) % (4 * q) = q * (b + 1) + r := by
      rw [Nat.mod_eq_of_lt hlt, hx_eq]
      ring
    have hdiv : ((x + q) % (4 * q)) / q = b + 1 := div_eq_of_eq_mul_add hr hmod
    rw [hdiv]
    change (b + 1) % 2 = 1 - b % 2
    omega
  · have hb_eq : b = 3 := by omega
    have hmod : (x + q) % (4 * q) = r :=
      mod_eq_of_eq_mul_add (q := 4 * q) (b := 1) (r := r) (by omega)
        (by rw [hx_eq, hb_eq]; ring)
    rw [hmod, Nat.div_eq_of_lt hr]
    change 0 % 2 = 1 - b % 2
    omega

private lemma div_even_add_one {h u : ℕ} (hh : Even h) (hu : Even u) (hlt : u < 2 * h) :
    (u + 1) / h = u / h := by
  rcases hh with ⟨k, rfl⟩
  rcases hu with ⟨t, rfl⟩
  by_cases h1 : t + t < k + k
  · rw [Nat.div_eq_of_lt (by omega : t + t + 1 < k + k), Nat.div_eq_of_lt h1]
  · have hdiv1 : (t + t + 1) / (k + k) = 1 :=
      div_eq_of_eq_mul_add (q := k + k) (b := 1) (r := t + t + 1 - (k + k))
        (by omega) (by omega)
    have hdiv0 : (t + t) / (k + k) = 1 :=
      div_eq_of_eq_mul_add (q := k + k) (b := 1) (r := t + t - (k + k))
        (by omega) (by omega)
    rw [hdiv1, hdiv0]

private lemma conjugateIdx_half_props {h : ℕ} (hh : Even h) (u : Fin (2 * h)) :
    u.1 / h ≤ 1 ∧ (conjugateIdx u).1 / h = 1 - u.1 / h ∧ (conjugateIdx u).1 % 2 = u.1 % 2 := by
  have hu := u.isLt
  rcases hh with ⟨t, rfl⟩
  have h2 : (2 * (t + t)) / 2 = t + t := by omega
  by_cases hlt : u.1 < t + t
  · have hd0 : u.1 / (t + t) = 0 := Nat.div_eq_of_lt hlt
    have hm : (conjugateIdx u).1 = u.1 + (t + t) := by
      rw [val_conjugateIdx, h2, Nat.mod_eq_of_lt (by omega)]
    have hd1 : (u.1 + (t + t)) / (t + t) = 1 :=
      div_eq_of_eq_mul_add (q := t + t) (b := 1) (r := u.1) hlt (by ring)
    rw [hd0, hm, hd1]
    exact ⟨by omega, by omega, by omega⟩
  · have hd0 : u.1 / (t + t) = 1 :=
      div_eq_of_eq_mul_add (q := t + t) (b := 1) (r := u.1 - (t + t)) (by omega) (by omega)
    have hm : (conjugateIdx u).1 = u.1 - (t + t) := by
      rw [val_conjugateIdx, h2]
      exact mod_eq_of_eq_mul_add (q := 2 * (t + t)) (b := 1) (r := u.1 - (t + t))
        (by omega) (by omega)
    have hd1 : (u.1 - (t + t)) / (t + t) = 0 := Nat.div_eq_of_lt (by omega)
    rw [hd0, hm, hd1]
    exact ⟨by omega, by omega, by omega⟩

private lemma card_filter_true_add_card_filter_false {n : ℕ} (P : Fin n → Bool) :
    #(univ.filter (fun i : Fin n ↦ P i = true)) +
      #(univ.filter (fun i : Fin n ↦ P i = false)) = n := by
  let T := univ.filter (fun i : Fin n ↦ P i = true)
  let F := univ.filter (fun i : Fin n ↦ P i = false)
  have hdisj : Disjoint T F := disjoint_left.mpr fun i hiT hiF ↦ by
    have h1 := (mem_filter.mp hiT).2; have h2 := (mem_filter.mp hiF).2; rw [h1] at h2
    exact Bool.noConfusion h2
  have hunion : T ∪ F = univ := by
    ext i; simp only [T, F, mem_union, mem_filter, mem_univ, true_and]; cases P i <;> simp
  change #T + #F = n
  rw [← card_union_of_disjoint hdisj, hunion, card_univ, Fintype.card_fin]

private lemma card_filter_eq_half_of_involutive_not {n : ℕ} (P : Fin n → Bool)
    (τ : Fin n → Fin n) (hτ : Function.Involutive τ) (hflip : ∀ i : Fin n, P (τ i) = !P i) :
    #(univ.filter (fun i : Fin n ↦ P i = true)) = n / 2 := by
  let T := univ.filter (fun i : Fin n ↦ P i = true)
  let F := univ.filter (fun i : Fin n ↦ P i = false)
  have himg : T.image τ = F := by
    ext i; simp only [T, F, mem_image, mem_filter, mem_univ, true_and]
    exact ⟨fun ⟨j, hj, hij⟩ ↦ by rw [← hij, hflip j, hj]; rfl,
      fun hi ↦ ⟨τ i, by rw [hflip i, hi]; rfl, hτ i⟩⟩
  have hcard_eq : #T = #F := by rw [← himg, card_image_of_injective _ hτ.injective]
  have hsum : #T + #F = n := card_filter_true_add_card_filter_false P
  change #T = n / 2
  omega

/-! ### Flip Mask, Shifted Squares, and General Margossian-to-Heffter Engine -/

/-- Zero-indexed entry-flip mask on `Fin n × Fin n` selecting the half of the cells of a
Margossian magic square from which `n^2 + 1` is subtracted (using the quarter-block parity rule
when `8 ∣ n` and the half-block row-parity rule when `n % 8 = 4`). -/
def magicFlipPred (n : ℕ) (i j : Fin n) : Bool :=
  if n % 8 == 0 then
    ((i.1 % 2) + ((j.1 / (n / 4)) % 2)) == 1
  else
    ((i.1 / (n / 2) + i.1 + j.1 / (n / 2)) % 2) == 1

/-- Definitional equation for `magicFlipPred`. -/
lemma magicFlipPred_def (n : ℕ) :
    magicFlipPred n = fun i j ↦
      if n % 8 == 0 then
        ((i.1 % 2) + ((j.1 / (n / 4)) % 2)) == 1
      else
        ((i.1 / (n / 2) + i.1 + j.1 / (n / 2)) % 2) == 1 := by
  rfl

@[simp, grind =]
lemma magicFlipPred_apply (n : ℕ) (i j : Fin n) :
    magicFlipPred n i j =
      if n % 8 == 0 then
        ((i.1 % 2) + ((j.1 / (n / 4)) % 2)) == 1
      else
        ((i.1 / (n / 2) + i.1 + j.1 / (n / 2)) % 2) == 1 := by
  rfl

/-- Matrix `M'` obtained from `M` by subtracting `n^2 + 1` at all cells `(i, j)` satisfying
`magicFlipPred n i j`. -/
def shiftedSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦
    if magicFlipPred n i j then M i j - ((n : ℤ) ^ 2 + 1) else M i j

/-- Definitional equation for `shiftedSquare`. -/
lemma shiftedSquare_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    shiftedSquare M = Matrix.of fun i j ↦
      if magicFlipPred n i j then M i j - ((n : ℤ) ^ 2 + 1) else M i j := by
  rfl

@[simp, grind =]
lemma shiftedSquare_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (i j : Fin n) :
    shiftedSquare M i j =
      if magicFlipPred n i j then M i j - ((n : ℤ) ^ 2 + 1) else M i j := by
  rfl

/-- Explicit shifted Margossian square `M'(n)` obtained by applying `shiftedSquare` to
`margossianSquare n`. -/
def shiftedMargossianSquare (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  shiftedSquare (margossianSquare n)

/-- Definitional equation for `shiftedMargossianSquare`. -/
lemma shiftedMargossianSquare_def (n : ℕ) :
    shiftedMargossianSquare n = shiftedSquare (margossianSquare n) := by
  rfl

@[simp, grind =]
lemma shiftedMargossianSquare_apply (n : ℕ) (i j : Fin n) :
    shiftedMargossianSquare n i j = shiftedSquare (margossianSquare n) i j := by
  rfl

/-- For every positive doubly-even order `n`, the flip predicate `magicFlipPred n` is invariant
under taking conjugate indices `(i + n/2, j + n/2)` modulo `n`. -/
theorem magicFlipPred_conjugateIdx {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) (i j : Fin n) :
    magicFlipPred n (conjugateIdx i) (conjugateIdx j) = magicFlipPred n i j := by
  rcases h4 with ⟨k, rfl⟩
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm : 0 < m := by omega
    have hn_eq : 4 * (m + m) = 8 * m := by ring
    revert i j
    rw [hn_eq]
    intro i j
    have hmod8 : ((8 * m) % 8 == 0) = true := by
      rw [show (8 * m) % 8 = 0 by omega]
      rfl
    simp only [magicFlipPred_apply, hmod8, ↓reduceIte,
      show (8 * m) / 4 = 2 * m by omega]
    have hi_par : (conjugateIdx i).1 % 2 = i.1 % 2 := by
      have hi := i.isLt
      rw [val_conjugateIdx, show (8 * m) / 2 = 4 * m by omega]
      by_cases hlt : i.1 < 4 * m
      · have hc : (i.1 + 4 * m) % (8 * m) = i.1 + 4 * m := Nat.mod_eq_of_lt (by omega)
        rw [hc]
        omega
      · have hc : (i.1 + 4 * m) % (8 * m) = i.1 - 4 * m :=
          mod_eq_of_eq_mul_add (q := 8 * m) (b := 1) (r := i.1 - 4 * m) (by omega) (by omega)
        rw [hc]
        omega
    have hj_par : ((conjugateIdx j).1 / (2 * m)) % 2 = (j.1 / (2 * m)) % 2 := by
      have hj : j.1 < 4 * (2 * m) := by linarith [j.isLt]
      have hcj : (conjugateIdx j).1 =
          ((j.1 + 2 * m) % (4 * (2 * m)) + 2 * m) % (4 * (2 * m)) := by
        let jn : ℕ := j.1
        rw [val_conjugateIdx]
        change (jn + 8 * m / 2) % (8 * m) =
          ((jn + 2 * m) % (4 * (2 * m)) + 2 * m) % (4 * (2 * m))
        rw [show 8 * m / 2 = 2 * m + 2 * m by omega,
          show 8 * m = 4 * (2 * m) by ring, Nat.mod_add_mod, Nat.add_assoc]
      rw [hcj]
      have hstep1 := div_mod_two_add_quarter (q := 2 * m) (by omega)
        (Nat.mod_lt (j.1 + 2 * m) (by omega))
      have hstep2 := div_mod_two_add_quarter (q := 2 * m) (by omega) hj
      omega
    rw [hi_par, hj_par]
  · have hn_eq : 4 * (2 * m + 1) = 2 * (4 * m + 2) := by ring
    revert i j
    rw [hn_eq]
    intro i j
    have hh : Even (4 * m + 2) := ⟨2 * m + 1, by ring⟩
    have hmod8 : (2 * (4 * m + 2) % 8 == 0) = false := by
      rw [show 2 * (4 * m + 2) % 8 = 4 by omega]
      rfl
    have hdiv2 : 2 * (4 * m + 2) / 2 = 4 * m + 2 := by omega
    simp only [magicFlipPred_apply, hmod8, Bool.false_eq_true, ↓reduceIte, hdiv2]
    obtain ⟨hi_le, hi_div, hi_par⟩ := conjugateIdx_half_props hh i
    obtain ⟨hj_le, hj_div, _⟩ := conjugateIdx_half_props hh j
    have hmod_eq :
        ((conjugateIdx i).1 / (4 * m + 2) + (conjugateIdx i).1 +
            (conjugateIdx j).1 / (4 * m + 2)) % 2 =
          (i.1 / (4 * m + 2) + i.1 + j.1 / (4 * m + 2)) % 2 := by
      omega
    rw [hmod_eq]

private lemma entry_bounds_of_isNormalMagicSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : IsNormalMagicSquare n M) (i j : Fin n) :
    1 ≤ M i j ∧ M i j ≤ (n : ℤ) ^ 2 := by
  have hmem : M i j ∈ matrixEntries M := mem_matrixEntries.mpr ⟨i, j, rfl⟩
  rw [(isNormalMagicSquare_iff.mp h).2.1, mem_Icc] at hmem
  exact hmem

/-- When `magicFlipPred n i j = true`, the shifted entry `shiftedSquare M i j` of a Margossian
magic square `M` equals `- M (conjugateIdx i) (conjugateIdx j)`. -/
lemma shiftedSquare_eq_neg_conjugate_of_true {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsMargossianMagicSquare n M) {i j : Fin n} (hflip : magicFlipPred n i j = true) :
    shiftedSquare M i j = -M (conjugateIdx i) (conjugateIdx j) := by
  simp only [shiftedSquare_apply, hflip, ↓reduceIte]
  linarith [hM.add_conjugate i j]

/-- An entry `shiftedSquare M i j` of a shifted Margossian magic square is positive if and only
if `magicFlipPred n i j = false`. -/
theorem shiftedSquare_pos_iff {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsMargossianMagicSquare n M) (i j : Fin n) :
    0 < shiftedSquare M i j ↔ magicFlipPred n i j = false := by
  obtain ⟨hlo, hhi⟩ :=
    entry_bounds_of_isNormalMagicSquare hM.isPandiagonalMagicSquare.isNormalMagicSquare i j
  rw [shiftedSquare_apply]
  cases magicFlipPred n i j <;> simp <;> omega

/-- For any Margossian magic square `M`, `shiftedSquare M` has pairwise distinct entries. -/
theorem injective_uncurry_shiftedSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsMargossianMagicSquare n M) :
    Function.Injective (Function.uncurry (shiftedSquare M)) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ heq
  dsimp [Function.uncurry] at heq
  have hinj := hM.isPandiagonalMagicSquare.isNormalMagicSquare.injective_uncurry
  have hpred : magicFlipPred n i₁ j₁ = magicFlipPred n i₂ j₂ := by
    cases hb₁ : magicFlipPred n i₁ j₁ <;> cases hb₂ : magicFlipPred n i₂ j₂
    · rfl
    · have hp₁ : 0 < shiftedSquare M i₁ j₁ := (shiftedSquare_pos_iff hM i₁ j₁).mpr hb₁
      have hp₂ : ¬ 0 < shiftedSquare M i₂ j₂ := by
        rw [shiftedSquare_pos_iff hM i₂ j₂, hb₂]; decide
      exact absurd (heq ▸ hp₁) hp₂
    · have hp₂ : 0 < shiftedSquare M i₂ j₂ := (shiftedSquare_pos_iff hM i₂ j₂).mpr hb₂
      have hp₁ : ¬ 0 < shiftedSquare M i₁ j₁ := by
        rw [shiftedSquare_pos_iff hM i₁ j₁, hb₁]; decide
      exact absurd (heq.symm ▸ hp₂) hp₁
    · rfl
  cases hb₁ : magicFlipPred n i₁ j₁
  · have hb₂ : magicFlipPred n i₂ j₂ = false := hpred.symm.trans hb₁
    simp only [shiftedSquare_apply, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at heq
    exact hinj heq
  · have hb₂ : magicFlipPred n i₂ j₂ = true := hpred.symm.trans hb₁
    rw [shiftedSquare_eq_neg_conjugate_of_true hM hb₁,
      shiftedSquare_eq_neg_conjugate_of_true hM hb₂, neg_inj] at heq
    have hc : (conjugateIdx i₁, conjugateIdx j₁) = (conjugateIdx i₂, conjugateIdx j₂) := hinj heq
    have hi : i₁ = i₂ := by
      rw [← conjugateIdx_conjugateIdx hM.even_n i₁, ← conjugateIdx_conjugateIdx hM.even_n i₂,
        Prod.mk.inj hc |>.1]
    have hj : j₁ = j₂ := by
      rw [← conjugateIdx_conjugateIdx hM.even_n j₁, ← conjugateIdx_conjugateIdx hM.even_n j₂,
        Prod.mk.inj hc |>.2]
    exact Prod.ext hi hj

/-- For any Margossian magic square `M` of positive doubly-even order `n`, the entry set
`matrixEntries (shiftedSquare M)` is an integer half-set of `[-n^2, n^2]`. -/
theorem isIntHalfSet_matrixEntries_shiftedSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h4 : 4 ∣ n) (hM : IsMargossianMagicSquare n M) :
    IsIntHalfSet (n * n) (matrixEntries (shiftedSquare M)) := by
  have hnorm := hM.isPandiagonalMagicSquare.isNormalMagicSquare
  have hn : 0 < n := (isNormalMagicSquare_iff.mp hnorm).1
  have hinj := hnorm.injective_uncurry
  have hnn : ((n * n : ℕ) : ℤ) = (n : ℤ) ^ 2 := by push_cast; ring
  rw [isIntHalfSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases mem_matrixEntries.mp hx with ⟨i, j, rfl⟩
    rw [hnn]
    cases hb : magicFlipPred n i j
    · obtain ⟨hlo, hhi⟩ := entry_bounds_of_isNormalMagicSquare hnorm i j
      simp only [shiftedSquare_apply, hb, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by linarith, hhi⟩
    · obtain ⟨hlo, hhi⟩ :=
        entry_bounds_of_isNormalMagicSquare hnorm (conjugateIdx i) (conjugateIdx j)
      rw [shiftedSquare_eq_neg_conjugate_of_true hM hb]
      exact ⟨by linarith, by linarith⟩
  · rintro hx
    rcases mem_matrixEntries.mp hx with ⟨i, j, heq⟩
    cases hb : magicFlipPred n i j
    · obtain ⟨hlo, _⟩ := entry_bounds_of_isNormalMagicSquare hnorm i j
      simp only [shiftedSquare_apply, hb, Bool.false_eq_true, ↓reduceIte] at heq
      omega
    · obtain ⟨hlo, _⟩ :=
        entry_bounds_of_isNormalMagicSquare hnorm (conjugateIdx i) (conjugateIdx j)
      rw [shiftedSquare_eq_neg_conjugate_of_true hM hb] at heq
      omega
  · intro x hx hnx
    rcases mem_matrixEntries.mp hx with ⟨i₁, j₁, rfl⟩
    rcases mem_matrixEntries.mp hnx with ⟨i₂, j₂, heq⟩
    cases hb₁ : magicFlipPred n i₁ j₁ <;> cases hb₂ : magicFlipPred n i₂ j₂
    · obtain ⟨h1, _⟩ := entry_bounds_of_isNormalMagicSquare hnorm i₁ j₁
      obtain ⟨h2, _⟩ := entry_bounds_of_isNormalMagicSquare hnorm i₂ j₂
      simp only [shiftedSquare_apply, hb₁, hb₂, Bool.false_eq_true, ↓reduceIte] at heq
      omega
    · rw [shiftedSquare_eq_neg_conjugate_of_true hM hb₂] at heq
      simp only [shiftedSquare_apply, hb₁, Bool.false_eq_true, ↓reduceIte, neg_inj] at heq
      have hc : (conjugateIdx i₂, conjugateIdx j₂) = (i₁, j₁) := hinj heq
      have hinv := magicFlipPred_conjugateIdx hn h4 i₂ j₂
      rw [Prod.mk.inj hc |>.1, Prod.mk.inj hc |>.2, hb₁, hb₂] at hinv
      exact Bool.noConfusion hinv
    · simp only [shiftedSquare_eq_neg_conjugate_of_true hM hb₁, neg_neg,
        shiftedSquare_apply, hb₂, Bool.false_eq_true, ↓reduceIte] at heq
      have hc : (i₂, j₂) = (conjugateIdx i₁, conjugateIdx j₁) := hinj heq
      have hinv := magicFlipPred_conjugateIdx hn h4 i₁ j₁
      rw [← Prod.mk.inj hc |>.1, ← Prod.mk.inj hc |>.2, hb₂, hb₁] at hinv
      exact Bool.noConfusion hinv
    · obtain ⟨h1, _⟩ :=
        entry_bounds_of_isNormalMagicSquare hnorm (conjugateIdx i₁) (conjugateIdx j₁)
      obtain ⟨h2, _⟩ :=
        entry_bounds_of_isNormalMagicSquare hnorm (conjugateIdx i₂) (conjugateIdx j₂)
      rw [shiftedSquare_eq_neg_conjugate_of_true hM hb₁,
        shiftedSquare_eq_neg_conjugate_of_true hM hb₂] at heq
      omega
  · intro x hx1 hxv
    rw [hnn] at hxv
    have hmem : x ∈ matrixEntries M := by
      rw [(isNormalMagicSquare_iff.mp hnorm).2.1, mem_Icc]
      exact ⟨hx1, hxv⟩
    rcases mem_matrixEntries.mp hmem with ⟨i, j, rfl⟩
    cases hb : magicFlipPred n i j
    · left
      refine mem_matrixEntries.mpr ⟨i, j, ?_⟩
      simp only [shiftedSquare_apply, hb, Bool.false_eq_true, ↓reduceIte]
    · right
      refine mem_matrixEntries.mpr ⟨conjugateIdx i, conjugateIdx j, ?_⟩
      have hb' : magicFlipPred n (conjugateIdx i) (conjugateIdx j) = true := by
        rw [magicFlipPred_conjugateIdx hn h4 i j, hb]
      rw [shiftedSquare_eq_neg_conjugate_of_true hM hb',
        conjugateIdx_conjugateIdx hM.even_n i, conjugateIdx_conjugateIdx hM.even_n j]

/-- Any `n`-cell transversal `p : Fin n → Fin n × Fin n` of a Margossian magic square `M` with sum
`n * (n^2 + 1) / 2` and `n / 2` cells satisfying `magicFlipPred` sums to zero and contains `n / 2`
positive entries in `shiftedSquare M`. -/
theorem sum_and_posPart_of_cellMap {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hM : IsMargossianMagicSquare n M)
    (p : Fin n → Fin n × Fin n) (hp : Function.Injective p)
    (hcnt : #(univ.filter (fun k : Fin n ↦ magicFlipPred n (p k).1 (p k).2 = true)) = n / 2)
    (hsum : ∑ k : Fin n, M (p k).1 (p k).2 = ((n * (n ^ 2 + 1) / 2 : ℕ) : ℤ)) :
    (∑ k : Fin n, shiftedSquare M (p k).1 (p k).2 = 0) ∧
      (#(univ.filter (fun k : Fin n ↦ 0 < shiftedSquare M (p k).1 (p k).2)) = n / 2) ∧
      (#(posPart (univ.image (fun k : Fin n ↦ shiftedSquare M (p k).1 (p k).2))) = n / 2) := by
  have hinjS := injective_uncurry_shiftedSquare hM
  have hinj_g : Function.Injective (fun k : Fin n ↦ shiftedSquare M (p k).1 (p k).2) :=
    fun k₁ k₂ h ↦ hp (hinjS h)
  have hsum_zero : ∑ k : Fin n, shiftedSquare M (p k).1 (p k).2 = 0 := by
    have hsplit : ∀ k : Fin n, shiftedSquare M (p k).1 (p k).2 =
        M (p k).1 (p k).2 -
          (if magicFlipPred n (p k).1 (p k).2 = true then ((n : ℤ) ^ 2 + 1) else 0) := by
      intro k; rw [shiftedSquare_apply]; cases magicFlipPred n (p k).1 (p k).2 <;> simp
    simp_rw [hsplit]
    rw [sum_sub_distrib, hsum, ← sum_filter, sum_const, hcnt, nsmul_eq_mul]
    rcases hM.even_n with ⟨t, rfl⟩
    have hd1 : (t + t) / 2 = t := by omega
    have hd2 : (t + t) * ((t + t) ^ 2 + 1) / 2 = t * ((t + t) ^ 2 + 1) := by
      have : (t + t) * ((t + t) ^ 2 + 1) = 2 * (t * ((t + t) ^ 2 + 1)) := by ring
      omega
    rw [hd1, hd2]; push_cast; ring
  have hpos_cells : #(univ.filter (fun k : Fin n ↦ 0 < shiftedSquare M (p k).1 (p k).2)) =
      n / 2 := by
    have hfilt : univ.filter (fun k : Fin n ↦ 0 < shiftedSquare M (p k).1 (p k).2) =
        univ.filter (fun k : Fin n ↦ magicFlipPred n (p k).1 (p k).2 = false) := by
      ext k; simp only [mem_filter, shiftedSquare_pos_iff hM]
    rw [hfilt]
    have htot :=
      card_filter_true_add_card_filter_false (fun k : Fin n ↦ magicFlipPred n (p k).1 (p k).2)
    rw [hcnt] at htot
    rcases hM.even_n with ⟨t, rfl⟩
    omega
  have hpos_img :
      #(posPart (univ.image (fun k : Fin n ↦ shiftedSquare M (p k).1 (p k).2))) = n / 2 := by
    rw [posPart_def, filter_image, card_image_of_injective _ hinj_g]; exact hpos_cells
  exact ⟨hsum_zero, hpos_cells, hpos_img⟩

private lemma isShiftableHeffterSpace_shiftedSquare_of_diag {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (h4 : 4 ∣ n) (hM : IsMargossianMagicSquare n M)
    (D : Finset (Finset ℤ))
    (hres : IsResolvableSpace (matrixEntries (shiftedSquare M)) (n * n) n 3
      ![rowClass (shiftedSquare M), colClass (shiftedSquare M), D])
    (hcnt_r : ∀ i : Fin n, #(univ.filter (fun j : Fin n ↦ magicFlipPred n i j = true)) = n / 2)
    (hcnt_c : ∀ j : Fin n, #(univ.filter (fun i : Fin n ↦ magicFlipPred n i j = true)) = n / 2)
    (hD_zero : Finset.IsZeroSumBlocks D)
    (hD_pos : ∀ B ∈ D, #(posPart B) = n / 2) :
    IsShiftableHeffterSpace (matrixEntries (shiftedSquare M)) (n * n) n 3
      ![rowClass (shiftedSquare M), colClass (shiftedSquare M), D] := by
  have hinjS := injective_uncurry_shiftedSquare hM
  rw [isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨isIntHalfSet_matrixEntries_shiftedSquare h4 hM, hres, ?_⟩, hM.even_n, ?_⟩
  · intro idx
    fin_cases idx
    · rw [Finset.isZeroSumBlocks_iff]
      intro B hB
      rcases mem_rowClass.mp hB with ⟨i, rfl⟩
      rw [sum_rowSet hinjS i]
      exact (sum_and_posPart_of_cellMap hM (fun j ↦ (i, j))
        (fun _ _ h ↦ (Prod.mk.inj h).2) (hcnt_r i) (hM.isPandiagonalMagicSquare.sum_row i)).1
    · rw [Finset.isZeroSumBlocks_iff]
      intro B hB
      rcases mem_colClass.mp hB with ⟨j, rfl⟩
      rw [sum_colSet hinjS j]
      exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, j))
        (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_c j) (hM.isPandiagonalMagicSquare.sum_col j)).1
    · exact hD_zero
  · intro idx B hB
    fin_cases idx
    · rcases mem_rowClass.mp hB with ⟨i, rfl⟩
      rw [rowSet_apply]
      exact (sum_and_posPart_of_cellMap hM (fun j ↦ (i, j))
        (fun _ _ h ↦ (Prod.mk.inj h).2) (hcnt_r i) (hM.isPandiagonalMagicSquare.sum_row i)).2.2
    · rcases mem_colClass.mp hB with ⟨j, rfl⟩
      rw [colSet_apply]
      exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, j))
        (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_c j) (hM.isPandiagonalMagicSquare.sum_col j)).2.2
    · exact hD_pos B hB

/-! ### Case 1 (`8 ∣ n`): Quarter-Block Involution and Full Diagonal Shiftability -/

private def pairSwap {n : ℕ} (hne : Even n) (i : Fin n) : Fin n :=
  ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by
    have hi := i.isLt
    rcases hne with ⟨k, rfl⟩
    split_ifs <;> omega⟩

private lemma pairSwap_involutive {n : ℕ} (hne : Even n) :
    Function.Involutive (pairSwap hne) := by
  intro i
  ext
  dsimp [pairSwap]
  have hi := i.isLt
  rcases hne with ⟨k, rfl⟩
  split_ifs <;> omega

private lemma val_pairSwap_mod_two {n : ℕ} (hne : Even n) (i : Fin n) :
    (pairSwap hne i).1 % 2 = 1 - i.1 % 2 := by
  dsimp [pairSwap]
  have hi := i.isLt
  rcases hne with ⟨k, rfl⟩
  split_ifs <;> omega

private def quarterSwap {m : ℕ} (hm : 0 < m) (i : Fin (8 * m)) : Fin (8 * m) :=
  ⟨if (i.1 / (2 * m)) % 2 = 0 then i.1 + 2 * m else i.1 - 2 * m, by
    have hi := i.isLt
    obtain ⟨b, hb_eq⟩ : ∃ b, i.1 / (2 * m) = b := ⟨_, rfl⟩
    let r := i.1 % (2 * m)
    have hr : r < 2 * m := Nat.mod_lt i.1 (by omega)
    have hi_eq : i.1 = (2 * m) * b + r := by
      rw [← hb_eq]
      exact (Nat.div_add_mod i.1 (2 * m)).symm
    have hb4 : b < 4 := by
      by_contra hge
      have := Nat.mul_le_mul_left (2 * m) (show 4 ≤ b by omega)
      omega
    split_ifs with hb
    · rw [hb_eq] at hb
      have hb02 : b = 0 ∨ b = 2 := by omega
      rcases hb02 with h0 | h2 <;> [rw [h0] at hi_eq; rw [h2] at hi_eq] <;> omega
    · omega⟩

private lemma quarterSwap_props {m : ℕ} (hm : 0 < m) (i : Fin (8 * m)) :
    quarterSwap hm (quarterSwap hm i) = i ∧
      (quarterSwap hm i).1 % 2 = i.1 % 2 ∧
      (((quarterSwap hm i).1 = i.1 + 2 * m) ∨ (i.1 = (quarterSwap hm i).1 + 2 * m)) := by
  have hi := i.isLt
  let q := 2 * m
  have hq : 0 < q := by omega
  obtain ⟨b, hb_eq⟩ : ∃ b, i.1 / q = b := ⟨_, rfl⟩
  let r := i.1 % q
  have hr : r < q := Nat.mod_lt i.1 hq
  have hi_eq : i.1 = q * b + r := by
    rw [← hb_eq]
    exact (Nat.div_add_mod i.1 q).symm
  by_cases hb : b % 2 = 0
  · have hqs : (quarterSwap hm i).1 = i.1 + q := by
      dsimp [quarterSwap, q] at hb_eq ⊢
      rw [hb_eq, ite_eq_left_iff.mpr fun h ↦ absurd hb h]
    have hdiv_qs : (quarterSwap hm i).1 / q = b + 1 :=
      div_eq_of_eq_mul_add hr (by rw [hqs, hi_eq]; ring)
    have hb1 : ((quarterSwap hm i).1 / q) % 2 = 1 := by omega
    refine ⟨?_, ?_, Or.inl hqs⟩
    · ext
      change (if ((quarterSwap hm i).1 / q) % 2 = 0 then (quarterSwap hm i).1 + q
        else (quarterSwap hm i).1 - q) = i.1
      rw [hb1]
      dsimp
      omega
    · rw [hqs]
      dsimp [q]
      omega
  · have hb_ge : 1 ≤ b := by omega
    have hqs : (quarterSwap hm i).1 = i.1 - q := by
      dsimp [quarterSwap, q] at hb_eq ⊢
      rw [hb_eq]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
    have hi_ge : q ≤ i.1 := by
      have : q * 1 ≤ q * b := Nat.mul_le_mul_left q hb_ge
      omega
    have hdiv_qs : (quarterSwap hm i).1 / q = b - 1 :=
      div_eq_of_eq_mul_add hr (by
        rw [hqs]
        zify [hi_ge, hb_ge] at hi_eq ⊢
        linarith)
    have hb0 : ((quarterSwap hm i).1 / q) % 2 = 0 := by omega
    refine ⟨?_, ?_, Or.inr (by omega)⟩
    · ext
      change (if ((quarterSwap hm i).1 / q) % 2 = 0 then (quarterSwap hm i).1 + q
        else (quarterSwap hm i).1 - q) = i.1
      rw [hb0]
      dsimp
      omega
    · rw [hqs]
      dsimp [q] at hi_ge ⊢
      omega

private lemma div_quarter_mod_two_of_step {m : ℕ} (hm : 0 < m) {x y : ℕ}
    (hx : x < 8 * m) (hy : y < 8 * m)
    (hstep : y = (x + 2 * m) % (8 * m) ∨ x = (y + 2 * m) % (8 * m)) :
    (y / (2 * m)) % 2 = 1 - (x / (2 * m)) % 2 := by
  let q := 2 * m
  have hq : 0 < q := by omega
  have h8m : 8 * m = 4 * q := by dsimp [q]; ring
  rw [h8m] at hx hy hstep
  change (y / q) % 2 = 1 - (x / q) % 2
  rcases hstep with rfl | hxy
  · exact div_mod_two_add_quarter hq hx
  · have h := div_mod_two_add_quarter hq hy
    rw [← hxy] at h
    omega

private lemma card_flip_eight_mul_lines {m : ℕ} (hm : 0 < m) :
    (∀ i : Fin (8 * m),
      #(univ.filter (fun j : Fin (8 * m) ↦ magicFlipPred (8 * m) i j = true)) =
        (8 * m) / 2) ∧
    (∀ j : Fin (8 * m),
      #(univ.filter (fun i : Fin (8 * m) ↦ magicFlipPred (8 * m) i j = true)) =
        (8 * m) / 2) ∧
    (∀ c : Fin (8 * m),
      #(univ.filter (fun i : Fin (8 * m) ↦
        magicFlipPred (8 * m) i (rightDiagCol c i) = true)) = (8 * m) / 2) ∧
    (∀ c : Fin (8 * m),
      #(univ.filter (fun i : Fin (8 * m) ↦
        magicFlipPred (8 * m) i (leftDiagCol c i) = true)) = (8 * m) / 2) := by
  have he : Even (8 * m) := ⟨4 * m, by ring⟩
  have hmod8 : ((8 * m) % 8 == 0) = true := by
    rw [show (8 * m) % 8 = 0 by omega]
    rfl
  have hdiv4 : (8 * m) / 4 = 2 * m := by omega
  have hmagic : ∀ u v : Fin (8 * m),
      magicFlipPred (8 * m) u v =
        (((u.1 % 2) + ((v.1 / (2 * m)) % 2)) % 2 == 1) := by
    intro u v
    simp only [magicFlipPred_apply, hmod8, ↓reduceIte, hdiv4]
    exact beq_one_eq_mod_two_beq_one (by omega)
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun c ↦ ?_, fun c ↦ ?_⟩
  · refine card_filter_eq_half_of_involutive_not _ (quarterSwap hm)
      (fun j ↦ (quarterSwap_props hm j).1) (fun j ↦ ?_)
    rw [hmagic, hmagic]
    have hstep : (quarterSwap hm j).1 = (j.1 + 2 * m) % (8 * m) ∨
        j.1 = ((quarterSwap hm j).1 + 2 * m) % (8 * m) := by
      rcases (quarterSwap_props hm j).2.2 with h1 | h2
      · exact Or.inl (by rw [Nat.mod_eq_of_lt (h1 ▸ (quarterSwap hm j).isLt)]; exact h1)
      · exact Or.inr (by rw [Nat.mod_eq_of_lt (h2 ▸ j.isLt)]; exact h2)
    have hd := div_quarter_mod_two_of_step hm j.isLt (quarterSwap hm j).isLt hstep
    exact mod_two_beq_one_not (by omega)
  · refine card_filter_eq_half_of_involutive_not _ (pairSwap he) (pairSwap_involutive he)
      (fun i ↦ ?_)
    rw [hmagic, hmagic]
    have hp := val_pairSwap_mod_two he i
    exact mod_two_beq_one_not (by omega)
  · refine card_filter_eq_half_of_involutive_not _ (quarterSwap hm)
      (fun i ↦ (quarterSwap_props hm i).1) (fun i ↦ ?_)
    rw [hmagic, hmagic]
    obtain ⟨_, hipar, histep⟩ := quarterSwap_props hm i
    have hcol_step : (rightDiagCol c (quarterSwap hm i)).1 =
          ((rightDiagCol c i).1 + 2 * m) % (8 * m) ∨
        (rightDiagCol c i).1 =
          ((rightDiagCol c (quarterSwap hm i)).1 + 2 * m) % (8 * m) := by
      rcases histep with h1 | h2
      · left
        rw [val_rightDiagCol, val_rightDiagCol, h1, Nat.mod_add_mod]
        congr 1; ring
      · right
        rw [val_rightDiagCol, val_rightDiagCol, h2, Nat.mod_add_mod]
        congr 1; ring
    have hd := div_quarter_mod_two_of_step hm (rightDiagCol c i).isLt
      (rightDiagCol c (quarterSwap hm i)).isLt hcol_step
    exact mod_two_beq_one_not (by omega)
  · refine card_filter_eq_half_of_involutive_not _ (quarterSwap hm)
      (fun i ↦ (quarterSwap_props hm i).1) (fun i ↦ ?_)
    rw [hmagic, hmagic]
    obtain ⟨_, hipar, histep⟩ := quarterSwap_props hm i
    have hcol_step : (leftDiagCol c (quarterSwap hm i)).1 =
          ((leftDiagCol c i).1 + 2 * m) % (8 * m) ∨
        (leftDiagCol c i).1 =
          ((leftDiagCol c (quarterSwap hm i)).1 + 2 * m) % (8 * m) := by
      have hi_lt := i.isLt
      have hqi_lt := (quarterSwap hm i).isLt
      rcases histep with h1 | h2
      · right
        rw [val_leftDiagCol, val_leftDiagCol, h1, Nat.mod_add_mod]
        congr 1; omega
      · left
        rw [val_leftDiagCol, val_leftDiagCol, h2, Nat.mod_add_mod]
        congr 1; omega
    have hd := div_quarter_mod_two_of_step hm (leftDiagCol c i).isLt
      (leftDiagCol c (quarterSwap hm i)).isLt hcol_step
    exact mod_two_beq_one_not (by omega)

/-- For any Margossian magic square `M` of positive order `n` divisible by `8`, the rows, columns,
and right diagonals of `shiftedSquare M` form a shiftable `(n^2, n; 3)` Heffter space on
`matrixEntries (shiftedSquare M)`. -/
theorem isShiftableHeffterSpace_shiftedSquare_of_eight_dvd {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (h8 : 8 ∣ n) (hM : IsMargossianMagicSquare n M) :
    IsShiftableHeffterSpace (matrixEntries (shiftedSquare M)) (n * n) n 3
      ![rowClass (shiftedSquare M), colClass (shiftedSquare M),
        rightDiagClass (shiftedSquare M)] := by
  have hn : 0 < n := (isNormalMagicSquare_iff.mp hM.isPandiagonalMagicSquare.isNormalMagicSquare).1
  have h4 : 4 ∣ n := dvd_trans (by decide : 4 ∣ 8) h8
  rcases h8 with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hinjS := injective_uncurry_shiftedSquare hM
  obtain ⟨hcnt_r, hcnt_c, hcnt_rd, _⟩ := card_flip_eight_mul_lines hm
  refine isShiftableHeffterSpace_shiftedSquare_of_diag h4 hM _
    (isResolvableSpace_rightDiags hn hinjS) hcnt_r hcnt_c ?_ ?_
  · rw [Finset.isZeroSumBlocks_iff]
    intro B hB
    rcases mem_rightDiagClass.mp hB with ⟨c, rfl⟩
    rw [sum_rightDiagSet hinjS c]
    exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, rightDiagCol c i))
      (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_rd c)
      (hM.isPandiagonalMagicSquare.sum_rightDiag c)).1
  · intro B hB
    rcases mem_rightDiagClass.mp hB with ⟨c, rfl⟩
    rw [rightDiagSet_apply]
    exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, rightDiagCol c i))
      (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_rd c)
      (hM.isPandiagonalMagicSquare.sum_rightDiag c)).2.2

/-- For any Margossian magic square `M` of positive order `n` divisible by `8`, the rows, columns,
and left diagonals of `shiftedSquare M` also form a shiftable `(n^2, n; 3)` Heffter space on
`matrixEntries (shiftedSquare M)`. -/
theorem isShiftableHeffterSpace_shiftedSquare_leftDiags_of_eight_dvd {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (h8 : 8 ∣ n) (hM : IsMargossianMagicSquare n M) :
    IsShiftableHeffterSpace (matrixEntries (shiftedSquare M)) (n * n) n 3
      ![rowClass (shiftedSquare M), colClass (shiftedSquare M),
        leftDiagClass (shiftedSquare M)] := by
  have hn : 0 < n := (isNormalMagicSquare_iff.mp hM.isPandiagonalMagicSquare.isNormalMagicSquare).1
  have h4 : 4 ∣ n := dvd_trans (by decide : 4 ∣ 8) h8
  rcases h8 with ⟨m, rfl⟩
  have hm : 0 < m := by omega
  have hinjS := injective_uncurry_shiftedSquare hM
  obtain ⟨hcnt_r, hcnt_c, _, hcnt_ld⟩ := card_flip_eight_mul_lines hm
  refine isShiftableHeffterSpace_shiftedSquare_of_diag h4 hM _
    (isResolvableSpace_leftDiags hn hinjS) hcnt_r hcnt_c ?_ ?_
  · rw [Finset.isZeroSumBlocks_iff]
    intro B hB
    rcases mem_leftDiagClass.mp hB with ⟨c, rfl⟩
    rw [sum_leftDiagSet hinjS c]
    exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, leftDiagCol c i))
      (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_ld c)
      (hM.isPandiagonalMagicSquare.sum_leftDiag c)).1
  · intro B hB
    rcases mem_leftDiagClass.mp hB with ⟨c, rfl⟩
    rw [leftDiagSet_apply]
    exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, leftDiagCol c i))
      (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_ld c)
      (hM.isPandiagonalMagicSquare.sum_leftDiag c)).2.2

/-! ### Case 2 (`n % 8 = 4`): Adjacent-Pair Involution and Good-Diagonal Shiftability -/

private lemma div_half_pairSwap {h : ℕ} (hh : Even h) (he : Even (2 * h)) (i : Fin (2 * h)) :
    (pairSwap he i).1 / h = i.1 / h := by
  by_cases hi_ev : i.1 % 2 = 0
  · have hu_ev : Even i.1 := Nat.even_iff.mpr hi_ev
    have hps : (pairSwap he i).1 = i.1 + 1 := by
      dsimp [pairSwap]
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd hi_ev hne]
    rw [hps]
    exact div_even_add_one hh hu_ev i.isLt
  · have hi'_ev : (pairSwap he i).1 % 2 = 0 := by
      have hp := val_pairSwap_mod_two he i
      omega
    have hu_ev : Even (pairSwap he i).1 := Nat.even_iff.mpr hi'_ev
    have hps : i.1 = (pairSwap he i).1 + 1 := by
      dsimp [pairSwap]
      split_ifs; omega
    conv_rhs => rw [hps]
    exact (div_even_add_one hh hu_ev (pairSwap he i).isLt).symm

private lemma div_half_rightDiagCol_pairSwap {h : ℕ} (hh : Even h) (he : Even (2 * h))
    {c : Fin (2 * h)} (hc : Even c.1) (i : Fin (2 * h)) :
    (rightDiagCol c (pairSwap he i)).1 / h = (rightDiagCol c i).1 / h := by
  have helper : ∀ u : Fin (2 * h), u.1 % 2 = 0 →
      (rightDiagCol c (pairSwap he u)).1 / h = (rightDiagCol c u).1 / h := by
    intro u hu_mod
    have hu_ev : Even u.1 := Nat.even_iff.mpr hu_mod
    have hps : (pairSwap he u).1 = u.1 + 1 := by
      dsimp [pairSwap]
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd hu_mod hne]
    have hw_lt : (rightDiagCol c u).1 < 2 * h := (rightDiagCol c u).isLt
    have hw_ev : Even (rightDiagCol c u).1 := by
      rw [val_rightDiagCol]
      exact even_mod_of_even (hu_ev.add hc) he
    have hw1_lt : (rightDiagCol c u).1 + 1 < 2 * h := by
      rcases hh with ⟨k, rfl⟩
      rcases hw_ev with ⟨a, ha⟩
      omega
    have hnext : (rightDiagCol c (pairSwap he u)).1 = (rightDiagCol c u).1 + 1 := by
      rw [val_rightDiagCol, hps]
      have hmod : (u.1 + 1 + c.1) % (2 * h) = ((u.1 + c.1) % (2 * h) + 1) % (2 * h) := by
        rw [Nat.mod_add_mod]
        congr 1; ring
      rw [hmod, ← val_rightDiagCol]
      exact Nat.mod_eq_of_lt hw1_lt
    rw [hnext]
    exact div_even_add_one hh hw_ev hw_lt
  by_cases hi : i.1 % 2 = 0
  · exact helper i hi
  · have hi' : (pairSwap he i).1 % 2 = 0 := by
      have hp := val_pairSwap_mod_two he i
      omega
    have h := helper (pairSwap he i) hi'
    rw [pairSwap_involutive he i] at h
    exact h.symm

private lemma div_half_leftDiagCol_pairSwap {h : ℕ} (hh : Even h) (he : Even (2 * h))
    {c : Fin (2 * h)} (hc : Odd c.1) (i : Fin (2 * h)) :
    (leftDiagCol c (pairSwap he i)).1 / h = (leftDiagCol c i).1 / h := by
  have helper : ∀ u : Fin (2 * h), u.1 % 2 = 0 →
      (leftDiagCol c (pairSwap he u)).1 / h = (leftDiagCol c u).1 / h := by
    intro u hu_mod
    have hu_ev : Even u.1 := Nat.even_iff.mpr hu_mod
    have hps : (pairSwap he u).1 = u.1 + 1 := by
      dsimp [pairSwap]
      rw [ite_eq_left_iff.mpr fun hne ↦ absurd hu_mod hne]
    have hw_lt : (leftDiagCol c (pairSwap he u)).1 < 2 * h := (leftDiagCol c (pairSwap he u)).isLt
    have hu'_lt : u.1 + 1 < 2 * h := hps ▸ (pairSwap he u).isLt
    have hw_ev : Even (leftDiagCol c (pairSwap he u)).1 := by
      rw [val_leftDiagCol, hps]
      have hnum_ev : Even (c.1 + 2 * (2 * h) - 2 - (u.1 + 1)) := by
        rw [Nat.even_iff]
        rcases hh with ⟨k, rfl⟩
        rcases hc with ⟨b, hb⟩
        omega
      exact even_mod_of_even hnum_ev he
    have hw1_lt : (leftDiagCol c (pairSwap he u)).1 + 1 < 2 * h := by
      rcases hh with ⟨k, rfl⟩
      rcases hw_ev with ⟨a, ha⟩
      omega
    have hprev : (leftDiagCol c u).1 = (leftDiagCol c (pairSwap he u)).1 + 1 := by
      rw [val_leftDiagCol]
      have hsub : c.1 + 2 * (2 * h) - 2 - u.1 =
          (c.1 + 2 * (2 * h) - 2 - (u.1 + 1)) + 1 := by omega
      rw [hsub, ← Nat.mod_add_mod, ← hps, ← val_leftDiagCol]
      exact Nat.mod_eq_of_lt hw1_lt
    rw [hprev]
    exact (div_even_add_one hh hw_ev hw_lt).symm
  by_cases hi : i.1 % 2 = 0
  · exact helper i hi
  · have hi' : (pairSwap he i).1 % 2 = 0 := by
      have hp := val_pairSwap_mod_two he i
      omega
    have h := helper (pairSwap he i) hi'
    rw [pairSwap_involutive he i] at h
    exact h.symm

private lemma card_flip_mod_eight_four_lines (m : ℕ) :
    let h := 4 * m + 2
    (∀ i : Fin (2 * h),
      #(univ.filter (fun j : Fin (2 * h) ↦ magicFlipPred (2 * h) i j = true)) =
        (2 * h) / 2) ∧
    (∀ j : Fin (2 * h),
      #(univ.filter (fun i : Fin (2 * h) ↦ magicFlipPred (2 * h) i j = true)) =
        (2 * h) / 2) ∧
    (∀ c : Fin (2 * h), Even c.1 →
      #(univ.filter (fun i : Fin (2 * h) ↦
        magicFlipPred (2 * h) i (rightDiagCol c i) = true)) = (2 * h) / 2) ∧
    (∀ c : Fin (2 * h), Odd c.1 →
      #(univ.filter (fun i : Fin (2 * h) ↦
        magicFlipPred (2 * h) i (leftDiagCol c i) = true)) = (2 * h) / 2) := by
  intro h
  have hh : Even h := ⟨2 * m + 1, by dsimp [h]; ring⟩
  have he : Even (2 * h) := ⟨h, by ring⟩
  have hmod8 : (2 * h % 8 == 0) = false := by
    have : (2 * h) % 8 = 4 := by dsimp [h]; omega
    rw [this]
    rfl
  have hdiv2 : (2 * h) / 2 = h := by dsimp [h]; omega
  have hmagic : ∀ u v : Fin (2 * h),
      magicFlipPred (2 * h) u v = (((u.1 / h + u.1 + v.1 / h) % 2) == 1) := by
    intro u v
    simp only [magicFlipPred_apply, hmod8, Bool.false_eq_true, ↓reduceIte, hdiv2]
  refine ⟨fun i ↦ ?_, fun j ↦ ?_, fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · refine card_filter_eq_half_of_involutive_not _ conjugateIdx (conjugateIdx_conjugateIdx he)
      (fun j ↦ ?_)
    rw [hmagic, hmagic]
    obtain ⟨hj_le, hj_div, _⟩ := conjugateIdx_half_props hh j
    exact mod_two_beq_one_not (by omega)
  · refine card_filter_eq_half_of_involutive_not _ (pairSwap he) (pairSwap_involutive he)
      (fun i ↦ ?_)
    rw [hmagic, hmagic, div_half_pairSwap hh he i]
    have hp := val_pairSwap_mod_two he i
    exact mod_two_beq_one_not (by omega)
  · refine card_filter_eq_half_of_involutive_not _ (pairSwap he) (pairSwap_involutive he)
      (fun i ↦ ?_)
    rw [hmagic, hmagic, div_half_pairSwap hh he i, div_half_rightDiagCol_pairSwap hh he hc i]
    have hp := val_pairSwap_mod_two he i
    exact mod_two_beq_one_not (by omega)
  · refine card_filter_eq_half_of_involutive_not _ (pairSwap he) (pairSwap_involutive he)
      (fun i ↦ ?_)
    rw [hmagic, hmagic, div_half_pairSwap hh he i, div_half_leftDiagCol_pairSwap hh he hc i]
    have hp := val_pairSwap_mod_two he i
    exact mod_two_beq_one_not (by omega)

/-- For any Margossian magic square `M` of order `n ≡ 4 (mod 8)`, the rows, columns, and good
diagonals of `shiftedSquare M` form a shiftable `(n^2, n; 3)` Heffter space on
`matrixEntries (shiftedSquare M)`. -/
theorem isShiftableHeffterSpace_shiftedSquare_of_mod_eight_eq_four {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℤ} (hmod : n % 8 = 4) (hM : IsMargossianMagicSquare n M) :
    IsShiftableHeffterSpace (matrixEntries (shiftedSquare M)) (n * n) n 3
      ![rowClass (shiftedSquare M), colClass (shiftedSquare M),
        goodDiagClass (shiftedSquare M)] := by
  let m := n / 8
  have hn_eq : n = 2 * (4 * m + 2) := by dsimp [m]; omega
  revert M
  rw [hn_eq]
  intro M hM
  have hn : 0 < 2 * (4 * m + 2) := by omega
  have h4 : 4 ∣ 2 * (4 * m + 2) := ⟨2 * m + 1, by ring⟩
  have hinjS := injective_uncurry_shiftedSquare hM
  obtain ⟨hcnt_r, hcnt_c, hcnt_rd, hcnt_ld⟩ := card_flip_mod_eight_four_lines m
  refine isShiftableHeffterSpace_shiftedSquare_of_diag h4 hM _
    (isResolvableSpace_even_goodDiags hn hM.even_n hinjS) hcnt_r hcnt_c ?_ ?_
  · rw [Finset.isZeroSumBlocks_iff]
    intro B hB
    rcases mem_goodDiagClass.mp hB with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [sum_rightDiagSet hinjS c]
      exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, rightDiagCol c i))
        (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_rd c hc)
        (hM.isPandiagonalMagicSquare.sum_rightDiag c)).1
    · rw [sum_leftDiagSet hinjS c]
      exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, leftDiagCol c i))
        (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_ld c hc)
        (hM.isPandiagonalMagicSquare.sum_leftDiag c)).1
  · intro B hB
    rcases mem_goodDiagClass.mp hB with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
    · rw [rightDiagSet_apply]
      exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, rightDiagCol c i))
        (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_rd c hc)
        (hM.isPandiagonalMagicSquare.sum_rightDiag c)).2.2
    · rw [leftDiagSet_apply]
      exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, leftDiagCol c i))
        (fun _ _ h ↦ (Prod.mk.inj h).1) (hcnt_ld c hc)
        (hM.isPandiagonalMagicSquare.sum_leftDiag c)).2.2

/-- There exists a shiftable `(n * n, n; 3)` Heffter space for every positive integer `n`
divisible by `4`. -/
theorem exists_isShiftableHeffterSpace_mul_self_of_four_dvd {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ (V : Finset ℤ) (classes : Fin 3 → Finset (Finset ℤ)),
      IsShiftableHeffterSpace V (n * n) n 3 classes := by
  have hM := isMargossianMagicSquare_margossianSquare hn h4
  have hcases : 8 ∣ n ∨ n % 8 = 4 := by
    rcases h4 with ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨m, by ring⟩
    · exact Or.inr (by omega)
  rcases hcases with h8 | hmod4
  · exact ⟨_, _, isShiftableHeffterSpace_shiftedSquare_of_eight_dvd h8 hM⟩
  · exact ⟨_, _, isShiftableHeffterSpace_shiftedSquare_of_mod_eight_eq_four hmod4 hM⟩

/-- There exists a shiftable `(n^2, n; 3)` Heffter space for every positive integer
`n ≡ 0 (mod 4)`. -/
theorem exists_isShiftableHeffterSpace_sq_of_four_dvd {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ∃ (V : Finset ℤ) (classes : Fin 3 → Finset (Finset ℤ)),
      IsShiftableHeffterSpace V (n ^ 2) n 3 classes := by
  rw [sq]
  exact exists_isShiftableHeffterSpace_mul_self_of_four_dvd hn h4

/-! ### Worked $4 \times 4$ and $8 \times 8$ Examples and Square Heffter Array Specialization -/

/-- Explicit $4 \times 4$ shifted Margossian array $M'(4)$ yielding a shiftable $(16, 4; 3)$
Heffter space via its rows, columns, and good diagonals. -/
def exampleMPrime4 : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![11, 2, -10, -3],
              ![-12, -1, 9, 4],
              ![-7, -14, 6, 15],
              ![8, 13, -5, -16]]

/-- Definitional equation for `exampleMPrime4`. -/
lemma exampleMPrime4_def :
    exampleMPrime4 =
      Matrix.of ![![11, 2, -10, -3],
                  ![-12, -1, 9, 4],
                  ![-7, -14, 6, 15],
                  ![8, 13, -5, -16]] := by
  rfl

@[simp, grind =]
lemma exampleMPrime4_apply (i j : Fin 4) :
    exampleMPrime4 i j =
      (![![11, 2, -10, -3],
         ![-12, -1, 9, 4],
         ![-7, -14, 6, 15],
         ![8, 13, -5, -16]] : Fin 4 → Fin 4 → ℤ) i j := by
  rfl

/-- `shiftedMargossianSquare 4` coincides entrywise with `exampleMPrime4`. -/
theorem shiftedMargossianSquare_four_eq_exampleMPrime4 :
    shiftedMargossianSquare 4 = exampleMPrime4 := by
  ext i j
  simp only [shiftedMargossianSquare_apply, shiftedSquare_apply, magicFlipPred_apply,
    margossianSquare_apply, margossianPerm_apply, margossianPair_apply, exampleMPrime4_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The rows, columns, and good diagonals of `exampleMPrime4` form a shiftable `(16, 4; 3)`
Heffter space. -/
theorem isShiftableHeffterSpace_exampleMPrime4 :
    IsShiftableHeffterSpace (matrixEntries exampleMPrime4) 16 4 3
      ![rowClass exampleMPrime4, colClass exampleMPrime4, goodDiagClass exampleMPrime4] := by
  rw [← shiftedMargossianSquare_four_eq_exampleMPrime4, shiftedMargossianSquare_def]
  exact isShiftableHeffterSpace_shiftedSquare_of_mod_eight_eq_four (by decide)
    (isMargossianMagicSquare_margossianSquare (by decide) (by decide))

/-- Explicit $8 \times 8$ shifted Margossian array $M'(8)$ yielding a shiftable $(64, 8; 3)$
Heffter space via its rows, columns, and right diagonals. -/
def exampleMPrime8 : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of
    ![![55, 42, -26, -63, 15, 18, -34, -7],
      ![-51, -46, 30, 59, -11, -22, 38, 3],
      ![53, 44, -28, -61, 13, 20, -36, -5],
      ![-56, -41, 25, 64, -16, -17, 33, 8],
      ![50, 47, -31, -58, 10, 23, -39, -2],
      ![-54, -43, 27, 62, -14, -19, 35, 6],
      ![52, 45, -29, -60, 12, 21, -37, -4],
      ![-49, -48, 32, 57, -9, -24, 40, 1]]

/-- Definitional equation for `exampleMPrime8`. -/
lemma exampleMPrime8_def :
    exampleMPrime8 =
      Matrix.of
        ![![55, 42, -26, -63, 15, 18, -34, -7],
          ![-51, -46, 30, 59, -11, -22, 38, 3],
          ![53, 44, -28, -61, 13, 20, -36, -5],
          ![-56, -41, 25, 64, -16, -17, 33, 8],
          ![50, 47, -31, -58, 10, 23, -39, -2],
          ![-54, -43, 27, 62, -14, -19, 35, 6],
          ![52, 45, -29, -60, 12, 21, -37, -4],
          ![-49, -48, 32, 57, -9, -24, 40, 1]] := by
  rfl

@[simp, grind =]
lemma exampleMPrime8_apply (i j : Fin 8) :
    exampleMPrime8 i j =
      (![![55, 42, -26, -63, 15, 18, -34, -7],
         ![-51, -46, 30, 59, -11, -22, 38, 3],
         ![53, 44, -28, -61, 13, 20, -36, -5],
         ![-56, -41, 25, 64, -16, -17, 33, 8],
         ![50, 47, -31, -58, 10, 23, -39, -2],
         ![-54, -43, 27, 62, -14, -19, 35, 6],
         ![52, 45, -29, -60, 12, 21, -37, -4],
         ![-49, -48, 32, 57, -9, -24, 40, 1]] : Fin 8 → Fin 8 → ℤ) i j := by
  rfl

/-- `shiftedMargossianSquare 8` coincides entrywise with `exampleMPrime8`. -/
theorem shiftedMargossianSquare_eight_eq_exampleMPrime8 :
    shiftedMargossianSquare 8 = exampleMPrime8 := by
  ext i j
  simp only [shiftedMargossianSquare_apply, shiftedSquare_apply, magicFlipPred_apply,
    margossianSquare_apply, margossianPerm_apply, margossianPair_apply, exampleMPrime8_apply]
  fin_cases i <;> fin_cases j <;> decide

/-- The rows, columns, and right diagonals of `exampleMPrime8` form a shiftable `(64, 8; 3)`
Heffter space. -/
theorem isShiftableHeffterSpace_exampleMPrime8 :
    IsShiftableHeffterSpace (matrixEntries exampleMPrime8) 64 8 3
      ![rowClass exampleMPrime8, colClass exampleMPrime8, rightDiagClass exampleMPrime8] := by
  rw [← shiftedMargossianSquare_eight_eq_exampleMPrime8, shiftedMargossianSquare_def]
  exact isShiftableHeffterSpace_shiftedSquare_of_eight_dvd (by decide)
    (isMargossianMagicSquare_margossianSquare (by decide) (by decide))

/-- Every shifted Margossian magic square of positive doubly-even order `n` is a totally filled
square shiftable integer Heffter array `H(n; n)`. -/
theorem isShiftableHeffterArray_shiftedSquare {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h4 : 4 ∣ n) (hM : IsMargossianMagicSquare n M) :
    IsShiftableHeffterArray n n (Matrix.of fun i j ↦ some (shiftedSquare M i j)) := by
  have hn : 0 < n := (isNormalMagicSquare_iff.mp hM.isPandiagonalMagicSquare.isNormalMagicSquare).1
  have hinjS := injective_uncurry_shiftedSquare hM
  have hhalf : IsIntHalfSet (n * n)
      ((univ : Finset (Fin n × Fin n)).image fun p ↦ shiftedSquare M p.1 p.2) := by
    rw [← matrixEntries_def]
    exact isIntHalfSet_matrixEntries_shiftedSquare h4 hM
  have hcases : 8 ∣ n ∨ n % 8 = 4 := by
    rcases h4 with ⟨k, rfl⟩
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl ⟨m, by ring⟩
    · exact Or.inr (by omega)
  have hrc : (∀ i : Fin n,
        #(univ.filter (fun j : Fin n ↦ magicFlipPred n i j = true)) = n / 2) ∧
      (∀ j : Fin n,
        #(univ.filter (fun i : Fin n ↦ magicFlipPred n i j = true)) = n / 2) := by
    rcases hcases with ⟨m, rfl⟩ | hmod4
    · have hm : 0 < m := by omega
      exact ⟨(card_flip_eight_mul_lines hm).1, (card_flip_eight_mul_lines hm).2.1⟩
    · let m := n / 8
      have hn_eq : n = 2 * (4 * m + 2) := by dsimp [m]; omega
      rw [hn_eq]
      exact ⟨(card_flip_mod_eight_four_lines m).1, (card_flip_mod_eight_four_lines m).2.1⟩
  refine IsShiftableHeffterArray.of_total hn hinjS hhalf
    (fun i ↦ ?_) (fun j ↦ ?_) hM.even_n (fun i ↦ ?_) (fun j ↦ ?_)
  · exact (sum_and_posPart_of_cellMap hM (fun j ↦ (i, j))
      (fun _ _ h ↦ (Prod.mk.inj h).2) (hrc.1 i) (hM.isPandiagonalMagicSquare.sum_row i)).1
  · exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, j))
      (fun _ _ h ↦ (Prod.mk.inj h).1) (hrc.2 j) (hM.isPandiagonalMagicSquare.sum_col j)).1
  · exact (sum_and_posPart_of_cellMap hM (fun j ↦ (i, j))
      (fun _ _ h ↦ (Prod.mk.inj h).2) (hrc.1 i) (hM.isPandiagonalMagicSquare.sum_row i)).2.1
  · exact (sum_and_posPart_of_cellMap hM (fun i ↦ (i, j))
      (fun _ _ h ↦ (Prod.mk.inj h).1) (hrc.2 j) (hM.isPandiagonalMagicSquare.sum_col j)).2.1

/-- For every positive doubly-even integer `n`, `shiftedMargossianSquare n` defines a square
shiftable integer Heffter array `H(n; n)`. -/
theorem isShiftableHeffterArray_shiftedMargossianSquare {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    IsShiftableHeffterArray n n
      (Matrix.of fun i j ↦ some (shiftedMargossianSquare n i j)) :=
  isShiftableHeffterArray_shiftedSquare h4 (isMargossianMagicSquare_margossianSquare hn h4)

/-! ### `(m * n, n; 3)` Resolvable Spaces, Combined Existence, and Non-Prime-Power Family -/

private def shiftRow {m n : ℕ} (hm : 0 < m) (f : Fin n → ℕ) (a : Fin m) (t : Fin n) : Fin m :=
  ⟨(a.1 + m - f t) % m, Nat.mod_lt _ hm⟩

private def shiftIdx {m n : ℕ} (hm : 0 < m) (f : Fin n → ℕ) (i : Fin m) (t : Fin n) : Fin m :=
  ⟨(i.1 + f t) % m, Nat.mod_lt _ hm⟩

private lemma shiftRow_eq_iff {m n : ℕ} (hm : 0 < m) {f : Fin n → ℕ}
    (hf : ∀ t : Fin n, f t < m) (a i : Fin m) (t : Fin n) :
    shiftRow hm f a t = i ↔ a = shiftIdx hm f i t := by
  simp only [Fin.ext_iff, shiftRow, shiftIdx]
  have ha := a.isLt
  have hi := i.isLt
  have hft := hf t
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hle : f t ≤ a.1
    · have hm1 : (a.1 + m - f t) % m = a.1 - f t :=
        mod_eq_of_eq_mul_add (q := m) (b := 1) (r := a.1 - f t) (by omega) (by omega)
      rw [hm1] at h
      have hsum : i.1 + f t = a.1 := by omega
      rw [hsum, Nat.mod_eq_of_lt ha]
    · have hm1 : (a.1 + m - f t) % m = a.1 + m - f t := Nat.mod_eq_of_lt (by omega)
      rw [hm1] at h
      have hm2 : (i.1 + f t) % m = a.1 :=
        mod_eq_of_eq_mul_add (q := m) (b := 1) (r := a.1) ha (by omega)
      exact hm2.symm
  · by_cases hlt : i.1 + f t < m
    · rw [Nat.mod_eq_of_lt hlt] at h
      exact mod_eq_of_eq_mul_add (q := m) (b := 1) (r := i.1) hi (by omega)
    · have hm2 : (i.1 + f t) % m = i.1 + f t - m :=
        mod_eq_of_eq_mul_add (q := m) (b := 1) (r := i.1 + f t - m) (by omega) (by omega)
      rw [hm2] at h
      rw [show a.1 + m - f t = i.1 by omega, Nat.mod_eq_of_lt hi]

private def shiftClass {m n : ℕ} (hm : 0 < m) (f : Fin n → ℕ) : Finset (Finset (Fin m × Fin n)) :=
  univ.image (fun a : Fin m ↦ univ.image (fun t : Fin n ↦ (shiftRow hm f a t, t)))

private lemma shiftClass_partition {m n : ℕ} (hm : 0 < m) {f : Fin n → ℕ}
    (hf : ∀ t : Fin n, f t < m) :
    (∀ B ∈ shiftClass hm f, #B = n) ∧
      (∀ B₁ ∈ shiftClass hm f, ∀ B₂ ∈ shiftClass hm f, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      (∀ B ∈ shiftClass hm f, B ⊆ (univ : Finset (Fin m × Fin n))) ∧
      (∀ p ∈ (univ : Finset (Fin m × Fin n)), ∃ B ∈ shiftClass hm f, p ∈ B) := by
  refine ⟨fun B hB ↦ ?_, fun B₁ hB₁ B₂ hB₂ hne ↦ ?_, fun B _ ↦ subset_univ B, fun p _ ↦ ?_⟩
  · rcases mem_image.mp hB with ⟨a, _, rfl⟩
    exact (card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2).trans (by simp)
  · rcases mem_image.mp hB₁ with ⟨a₁, _, rfl⟩
    rcases mem_image.mp hB₂ with ⟨a₂, _, rfl⟩
    rw [disjoint_left]
    intro p hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨t, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨t', _, heq⟩
    obtain ⟨hrow, ht⟩ := Prod.mk.inj heq
    subst ht
    have ha : a₁ = a₂ :=
      ((shiftRow_eq_iff hm hf a₁ _ t').mp rfl).trans
        ((shiftRow_eq_iff hm hf a₂ _ t').mp hrow).symm
    exact hne (ha ▸ rfl)
  · refine ⟨univ.image (fun t : Fin n ↦ (shiftRow hm f (shiftIdx hm f p.1 p.2) t, t)),
      mem_image.mpr ⟨_, mem_univ _, rfl⟩,
      mem_image.mpr ⟨p.2, mem_univ _, Prod.ext ((shiftRow_eq_iff hm hf _ p.1 p.2).mpr rfl) rfl⟩⟩

private lemma card_inter_shiftClass_le_one {m n : ℕ} (hm : 0 < m) {f g : Fin n → ℕ}
    (hf : ∀ t : Fin n, f t < m) (hg : ∀ t : Fin n, g t < m)
    (hinj : Function.Injective (fun t : Fin n ↦ (g t + m - f t) % m))
    {A B : Finset (Fin m × Fin n)} (hA : A ∈ shiftClass hm f) (hB : B ∈ shiftClass hm g) :
    #(A ∩ B) ≤ 1 := by
  rcases mem_image.mp hA with ⟨a, _, rfl⟩
  rcases mem_image.mp hB with ⟨b, _, rfl⟩
  refine card_le_one.mpr fun p₁ hp₁ p₂ hp₂ ↦ ?_
  rcases mem_image.mp (mem_inter.mp hp₁).1 with ⟨t₁, _, rfl⟩
  rcases mem_image.mp (mem_inter.mp hp₁).2 with ⟨t₁', _, heq₁⟩
  rcases mem_image.mp (mem_inter.mp hp₂).1 with ⟨t₂, _, rfl⟩
  rcases mem_image.mp (mem_inter.mp hp₂).2 with ⟨t₂', _, heq₂⟩
  obtain ⟨hr₁, ht₁⟩ := Prod.mk.inj heq₁
  obtain ⟨hr₂, ht₂⟩ := Prod.mk.inj heq₂
  subst ht₁
  subst ht₂
  let δ : Fin n → ℕ := fun t ↦ (g t + m - f t) % m
  have hδ_lt : ∀ t : Fin n, δ t < m := fun t ↦ Nat.mod_lt _ hm
  have hrel : ∀ t : Fin n, shiftRow hm g b t = shiftRow hm f a t →
      δ t = (b.1 + m - a.1) % m := by
    intro t hr
    let i := shiftRow hm f a t
    have ha_eq : a.1 = (i.1 + f t) % m := congrArg Fin.val ((shiftRow_eq_iff hm hf a i t).mp rfl)
    have hb_eq : b.1 = (i.1 + g t) % m := congrArg Fin.val ((shiftRow_eq_iff hm hg b i t).mp hr)
    have hf_lt := hf t
    have hmod_b : (a.1 + δ t) % m = b.1 := by
      dsimp [δ]
      rw [ha_eq, Nat.mod_add_mod, Nat.add_mod_mod,
        show i.1 + f t + (g t + m - f t) = i.1 + g t + m by omega,
        Nat.add_mod_right, ← hb_eq]
    have h1 := shiftRow_eq_iff hm (f := fun _ : Fin n ↦ a.1) (fun _ ↦ a.isLt) b ⟨δ t, hδ_lt t⟩ t
    have h2 : shiftRow hm (fun _ : Fin n ↦ a.1) b t = ⟨δ t, hδ_lt t⟩ :=
      h1.mpr (Fin.ext (by dsimp [shiftIdx]; rw [Nat.add_comm (δ t) a.1, hmod_b]))
    exact (congrArg Fin.val h2).symm
  have ht : t₁' = t₂' := hinj ((hrel t₁' hr₁).trans (hrel t₂' hr₂).symm)
  subst ht
  rfl

private lemma isResolvableSpace_of_shiftPair {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {d s : Fin n → ℕ} (hd : ∀ t : Fin n, d t < m) (hs : ∀ t : Fin n, s t < m)
    (hd_inj : Function.Injective d) (hs_inj : Function.Injective s)
    (hdiff_inj : Function.Injective (fun t : Fin n ↦ (s t + m - d t) % m)) :
    IsResolvableSpace (univ : Finset (Fin m × Fin n)) (m * n) n 3
      ![shiftClass hm (fun _ ↦ 0), shiftClass hm d, shiftClass hm s] := by
  have h0 : ∀ _ : Fin n, 0 < m := fun _ ↦ hm
  have hd0_inj : Function.Injective (fun t : Fin n ↦ (d t + m - 0) % m) := by
    intro t₁ t₂ h
    simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (hd _)] at h
    exact hd_inj h
  have hs0_inj : Function.Injective (fun t : Fin n ↦ (s t + m - 0) % m) := by
    intro t₁ t₂ h
    simp only [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt (hs _)] at h
    exact hs_inj h
  rw [isResolvableSpace_iff]
  refine ⟨Nat.mul_pos hm hn, hn, by decide, by simp, ?_, ?_⟩
  · intro idx
    fin_cases idx
    · exact shiftClass_partition hm h0
    · exact shiftClass_partition hm hd
    · exact shiftClass_partition hm hs
  · intro i j hij A hA B hB
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact card_inter_shiftClass_le_one hm h0 hd hd0_inj hA hB
    · exact card_inter_shiftClass_le_one hm h0 hs hs0_inj hA hB
    · rw [inter_comm]; exact card_inter_shiftClass_le_one hm h0 hd hd0_inj hB hA
    · exact absurd rfl hij
    · exact card_inter_shiftClass_le_one hm hd hs hdiff_inj hA hB
    · rw [inter_comm]; exact card_inter_shiftClass_le_one hm h0 hs hs0_inj hB hA
    · rw [inter_comm]; exact card_inter_shiftClass_le_one hm hd hs hdiff_inj hB hA
    · exact absurd rfl hij

/-- For every pair of integers `(m, n)` with `1 ≤ n ≤ m`, there exists a resolvable `(mn, n; 3)`
space on `Fin m × Fin n`. -/
theorem exists_isResolvableSpace_mul_three {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∃ (V : Finset (Fin m × Fin n)) (classes : Fin 3 → Finset (Finset (Fin m × Fin n))),
      IsResolvableSpace V (m * n) n 3 classes := by
  rcases eq_or_lt_of_le hnm with rfl | hlt
  · let A : Matrix (Fin n) (Fin n) (Fin n × Fin n) := Matrix.of Prod.mk
    exact ⟨matrixEntries A, ![rowClass A, colClass A, rightDiagClass A],
      isResolvableSpace_rightDiags hn (fun _ _ h ↦ h)⟩
  · have hm : 0 < m := by omega
    rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · let d : Fin n → ℕ := fun t ↦ if t.1 < q then t.1 else t.1 + 1
      let s : Fin n → ℕ := fun t ↦ if t.1 < q then 2 * t.1 else 2 * (t.1 - q) + 1
      have hd_lt : ∀ t : Fin n, d t < q + q := by
        intro t; have := t.isLt; dsimp [d]; split_ifs <;> omega
      have hs_lt : ∀ t : Fin n, s t < q + q := by
        intro t; have := t.isLt; dsimp [s]; split_ifs <;> omega
      have hd_inj : Function.Injective d := by
        intro t₁ t₂ h
        ext; have := t₁.isLt; have := t₂.isLt; dsimp [d] at h; split_ifs at h <;> omega
      have hs_inj : Function.Injective s := by
        intro t₁ t₂ h
        ext; have := t₁.isLt; have := t₂.isLt; dsimp [s] at h; split_ifs at h <;> omega
      have hdiff : ∀ t : Fin n, (s t + (q + q) - d t) % (q + q) = t.1 := by
        intro t
        have ht := t.isLt
        dsimp [d, s]
        split_ifs with htq
        · rw [show 2 * t.1 + (q + q) - t.1 = t.1 + (q + q) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · rw [show 2 * (t.1 - q) + 1 + (q + q) - (t.1 + 1) = t.1 by omega,
            Nat.mod_eq_of_lt (by omega)]
      have hdiff_inj : Function.Injective (fun t : Fin n ↦ (s t + (q + q) - d t) % (q + q)) := by
        simp_rw [hdiff]
        exact Fin.val_injective
      exact ⟨univ, _,
        isResolvableSpace_of_shiftPair hm hn hd_lt hs_lt hd_inj hs_inj hdiff_inj⟩
    · let d : Fin n → ℕ := fun t ↦ t.1
      let s : Fin n → ℕ := fun t ↦ (2 * t.1) % (2 * q + 1)
      have hd_lt : ∀ t : Fin n, d t < 2 * q + 1 := fun t ↦ by have := t.isLt; dsimp [d]; omega
      have hs_lt : ∀ t : Fin n, s t < 2 * q + 1 := fun t ↦ Nat.mod_lt _ hm
      have hd_inj : Function.Injective d := Fin.val_injective
      have hs_inj : Function.Injective s := by
        intro t₁ t₂ h
        ext
        have h1 := t₁.isLt; have h2 := t₂.isLt
        dsimp [s] at h
        have hs1 : (2 * t₁.1) % (2 * q + 1) =
            if 2 * t₁.1 < 2 * q + 1 then 2 * t₁.1 else 2 * t₁.1 - (2 * q + 1) := by
          split_ifs with hlt1
          · exact Nat.mod_eq_of_lt hlt1
          · exact mod_eq_of_eq_mul_add (q := 2 * q + 1) (b := 1) (r := 2 * t₁.1 - (2 * q + 1))
              (by omega) (by omega)
        have hs2 : (2 * t₂.1) % (2 * q + 1) =
            if 2 * t₂.1 < 2 * q + 1 then 2 * t₂.1 else 2 * t₂.1 - (2 * q + 1) := by
          split_ifs with hlt2
          · exact Nat.mod_eq_of_lt hlt2
          · exact mod_eq_of_eq_mul_add (q := 2 * q + 1) (b := 1) (r := 2 * t₂.1 - (2 * q + 1))
              (by omega) (by omega)
        rw [hs1, hs2] at h
        split_ifs at h <;> omega
      have hdiff : ∀ t : Fin n, (s t + (2 * q + 1) - d t) % (2 * q + 1) = t.1 := by
        intro t
        have ht := t.isLt
        dsimp [d, s]
        have hsub : (2 * t.1) % (2 * q + 1) + (2 * q + 1) - t.1 =
            (2 * t.1) % (2 * q + 1) + (2 * q + 1 - t.1) := by omega
        rw [hsub, Nat.mod_add_mod,
          show 2 * t.1 + (2 * q + 1 - t.1) = t.1 + (2 * q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hdiff_inj :
          Function.Injective (fun t : Fin n ↦ (s t + (2 * q + 1) - d t) % (2 * q + 1)) := by
        simp_rw [hdiff]
        exact Fin.val_injective
      exact ⟨univ, _,
        isResolvableSpace_of_shiftPair hm hn hd_lt hs_lt hd_inj hs_inj hdiff_inj⟩

/-- There exists a shiftable `(16 * ℓ^2 * m * n, 4 * ℓ * n; 3)` Heffter space for every triple
of positive integers `(ℓ, m, n)` with `n ≤ m`. -/
theorem exists_isShiftableHeffterSpace_sixteen_mul {ℓ m n : ℕ} (hℓ : 0 < ℓ) (hn : 0 < n)
    (hnm : n ≤ m) :
    ∃ (V : Finset ℤ) (classes : Fin 3 → Finset (Finset ℤ)),
      IsShiftableHeffterSpace V (16 * ℓ ^ 2 * m * n) (4 * ℓ * n) 3 classes := by
  obtain ⟨V₁, 𝒜, hA⟩ :=
    exists_isShiftableHeffterSpace_sq_of_four_dvd (n := 4 * ℓ) (by omega) ⟨ℓ, rfl⟩
  obtain ⟨W, ℬ, hB⟩ := exists_isResolvableSpace_mul_three hn hnm
  obtain ⟨U, 𝒬, hU⟩ := exists_isShiftableHeffterSpace_mul hA hB
  rw [show (4 * ℓ) ^ 2 * (m * n) = 16 * ℓ ^ 2 * m * n by ring] at hU
  exact ⟨U, 𝒬, hU⟩

/-- For every integer `ℓ` not divisible by `3`, `2 * (16 * ℓ^2) + 1` is not a prime power and
there exist both a shiftable `(16 * ℓ^2, 4 * ℓ; 3)` integer Heffter space and a
`(16 * ℓ^2, 4 * ℓ; 3)` Heffter space over `ZMod (2 * (16 * ℓ^2) + 1)`. -/
theorem exists_shiftable_three_and_not_isPrimePow {ℓ : ℕ} (h3 : ¬ 3 ∣ ℓ) :
    ¬ IsPrimePow (2 * (16 * ℓ ^ 2) + 1) ∧
      (∃ (V : Finset ℤ) (classes : Fin 3 → Finset (Finset ℤ)),
        IsShiftableHeffterSpace V (16 * ℓ ^ 2) (4 * ℓ) 3 classes) ∧
      ∃ (V' : Finset (ZMod (2 * (16 * ℓ ^ 2) + 1)))
        (classes' : Fin 3 → Finset (Finset (ZMod (2 * (16 * ℓ ^ 2) + 1)))),
        IsHeffterSpace V' (16 * ℓ ^ 2) (4 * ℓ) 3 classes' := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ h3 ⟨0, by omega⟩
  obtain ⟨V, classes, hS⟩ := exists_isShiftableHeffterSpace_sixteen_mul hℓ Nat.one_pos le_rfl
  simp only [mul_one] at hS
  exact ⟨not_isPrimePow_two_mul_sixteen_sq_add_one h3, ⟨V, classes, hS⟩,
    ⟨_, _, hS.isIntHeffterSpace.isHeffterSpace_zmod⟩⟩

/-- There are infinitely many positive integers `v` for which `2 * v + 1` is not a prime power
and a shiftable `(v, k; 3)` Heffter space exists. -/
theorem infinite_not_isPrimePow_exists_isShiftableHeffterSpace_three :
    Set.Infinite {v : ℕ | ¬ IsPrimePow (2 * v + 1) ∧
      ∃ (k : ℕ) (V : Finset ℤ) (classes : Fin 3 → Finset (Finset ℤ)),
        IsShiftableHeffterSpace V v k 3 classes} := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 16 * (3 * m + 1) ^ 2)
    (fun m₁ m₂ h ↦ by dsimp at h; nlinarith) fun m ↦ ?_
  have h3 : ¬ 3 ∣ (3 * m + 1) := by omega
  obtain ⟨hnp, ⟨V, classes, hS⟩, _⟩ := exists_shiftable_three_and_not_isPrimePow h3
  exact ⟨hnp, 4 * (3 * m + 1), V, classes, hS⟩

/-- There are infinitely many positive integers `v` for which `2 * v + 1` is not a prime power
and a `(v, k; 3)` Heffter space over `ZMod (2 * v + 1)` exists. -/
theorem infinite_not_isPrimePow_exists_isHeffterSpace_three :
    Set.Infinite {v : ℕ | ¬ IsPrimePow (2 * v + 1) ∧
      ∃ (k : ℕ) (V : Finset (ZMod (2 * v + 1)))
        (classes : Fin 3 → Finset (Finset (ZMod (2 * v + 1)))),
        IsHeffterSpace V v k 3 classes} := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ ↦ 16 * (3 * m + 1) ^ 2)
    (fun m₁ m₂ h ↦ by dsimp at h; nlinarith) fun m ↦ ?_
  have h3 : ¬ 3 ∣ (3 * m + 1) := by omega
  obtain ⟨hnp, _, ⟨V', classes', hH⟩⟩ := exists_shiftable_three_and_not_isPrimePow h3
  exact ⟨hnp, 4 * (3 * m + 1), V', classes', hH⟩

end Papers.arxiv_2412_15685
