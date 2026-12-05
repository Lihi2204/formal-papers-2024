module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Montejano, "Rainbow considerations
   around the Hales-Jewett theorem", arXiv:2403.13726, https://arxiv.org/abs/2403.13726.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.ArithmeticProgression
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2403_13726.Defs

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Exponential Rainbow-Free Colorings and AP Bridge (`arXiv:2403.13726v1`)

Formalizes Montejano's recursive `(t / 2) ^ n`-coloring of `C_t^n` for even `t ≥ 4`, the negative
resolution of Question 1.4, and the base-`t` correspondence between geometric/combinatorial lines
in `C_t^n` and `t`-term arithmetic progressions in `[1, t ^ n]` (together with van der Waerden's
theorem from Hales–Jewett) from Amanda Montejano's *Rainbow considerations around the Hales-Jewett
theorem* (`arXiv:2403.13726v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_13726.montejanoColoring`: recursive `(t / 2) ^ n`-coloring of `C_t^n`
  for even `t ≥ 2`, with `montejanoColoring_zero`, `montejanoColoring_one`,
  `montejanoColoring_succ`, and explicit `C_6^1` / `C_6^2` table evaluations
  `montejanoColoring_six_one_table` and `montejanoColoring_six_two_table`.
- `Papers.arxiv_2403_13726.card_colorClass_montejanoColoring`,
  `Papers.arxiv_2403_13726.montejanoColoring_isBalanced`: every color class of
  `montejanoColoring` has cardinality `2 ^ n`.
- `Papers.arxiv_2403_13726.montejanoColoring_eq_zero_one_of_geometricLine`,
  `Papers.arxiv_2403_13726.montejanoColoring_isRainbowFree`: `montejanoColoring` assigns equal
  colors to the first two points of any geometric line, hence is rainbow-free.
- `Papers.arxiv_2403_13726.exists_balanced_pow_div_two_rainbowFree_coloring`,
  `Papers.arxiv_2403_13726.exists_balanced_pow_div_two_no_rainbow_combinatorialLine`,
  `Papers.arxiv_2403_13726.exists_large_balanced_rainbowFree_coloring`,
  `Papers.arxiv_2403_13726.not_exists_uniform_rainbow_threshold`:
  existence of balanced `(t / 2) ^ n`-colorings of `C_t^n` without rainbow geometric or
  combinatorial lines and negative resolution of Question 1.4.
- `Papers.arxiv_2403_13726.cubeDigitSum`, `Papers.arxiv_2403_13726.cubeToIcc`,
  `Papers.arxiv_2403_13726.image_univ_cubeToIcc`,
  `Papers.arxiv_2403_13726.image_cubeToIcc_mem_arithProgs_of_isGeometricLine`,
  `Papers.arxiv_2403_13726.image_cubeToIcc_mem_arithProgs_of_isCombinatorialLine`,
  `Papers.arxiv_2403_13726.vanDerWaerden_of_halesJewett`:
  base-`t` bijection `C_t^n → [1, t ^ n]` mapping every geometric and combinatorial line to a
  nonconstant `t`-term arithmetic progression, and the deduction of van der Waerden's theorem from
  the Hales–Jewett theorem.

## Source correspondence

- `main.tex` lines 100, 126: Hales–Jewett implies van der Waerden's
  theorem (`main.tex:100`) and the mapping `C_t^n → [1, t ^ n]` sending combinatorial and
  geometric lines to `t`-term arithmetic progressions (`main.tex:126`).
- `main.tex` lines 128–136: Question `\ref{q:2}` and Theorem
  `\ref{thm:main}`.
- `main.tex` lines 189–252: Proof of Theorem `\ref{thm:main}`,
  example tables for `C_6^1` and `C_6^2` (`main.tex:200-221`), Claim 1 (`main.tex:226-235`), and
  Claim 2 (`main.tex:238-251`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2403_13726

/-! ### 1. Recursive Exponential Coloring of `C_t^n` -/

section RecursiveColoring

private lemma div_two_lt_div_two {t a : ℕ} (heven : Even t) (ha : a < t) : a / 2 < t / 2 := by
  obtain ⟨m, rfl⟩ := heven
  omega

/-- Recursive `(t / 2) ^ n`-coloring `g_n` of `C_t^n` for even `t ≥ 2`:
`g_0(_) = 0` and `g_{n + 1}(x) = g_n(Fin.init x) + (t / 2) ^ n * ⌊x_n / 2⌋`. -/
def montejanoColoring (t : ℕ) (ht : 2 ≤ t) (heven : Even t) :
    ∀ n : ℕ, (Fin n → Fin t) → Fin ((t / 2) ^ n)
  | 0, _ => ⟨0, by simp⟩
  | n + 1, x =>
    ⟨(montejanoColoring t ht heven n (Fin.init x)).1 +
        (t / 2) ^ n * ((x (Fin.last n)).1 / 2), by
      have ha : (montejanoColoring t ht heven n (Fin.init x)).1 < (t / 2) ^ n :=
        (montejanoColoring t ht heven n (Fin.init x)).2
      have hb : (x (Fin.last n)).1 / 2 < t / 2 :=
        div_two_lt_div_two heven (x (Fin.last n)).2
      calc
        (montejanoColoring t ht heven n (Fin.init x)).1 +
            (t / 2) ^ n * ((x (Fin.last n)).1 / 2)
            < (t / 2) ^ n + (t / 2) ^ n * ((x (Fin.last n)).1 / 2) :=
          Nat.add_lt_add_right ha _
        _ = (t / 2) ^ n * ((x (Fin.last n)).1 / 2 + 1) := by ring
        _ ≤ (t / 2) ^ n * (t / 2) := Nat.mul_le_mul_left _ hb
        _ = (t / 2) ^ (n + 1) := (pow_succ (t / 2) n).symm⟩

/-- Value of `montejanoColoring` in dimension `0`. -/
@[simp]
theorem montejanoColoring_zero {t : ℕ} (ht : 2 ≤ t) (heven : Even t) (x : Fin 0 → Fin t) :
    (montejanoColoring t ht heven 0 x).1 = 0 := by
  rfl

/-- Recursive value of `montejanoColoring` in dimension `n + 1`. -/
@[simp]
theorem montejanoColoring_succ {t : ℕ} (ht : 2 ≤ t) (heven : Even t) (n : ℕ)
    (x : Fin (n + 1) → Fin t) :
    (montejanoColoring t ht heven (n + 1) x).1 =
      (montejanoColoring t ht heven n (Fin.init x)).1 +
        (t / 2) ^ n * ((x (Fin.last n)).1 / 2) := by
  rfl

/-- Base-dimension formula `g_1(x) = ⌊x_0 / 2⌋` for `montejanoColoring`. -/
theorem montejanoColoring_one {t : ℕ} (ht : 2 ≤ t) (heven : Even t) (x : Fin 1 → Fin t) :
    (montejanoColoring t ht heven 1 x).1 = (x 0).1 / 2 := by
  rw [montejanoColoring_succ, montejanoColoring_zero, zero_add, pow_zero, one_mul, Fin.last_zero]

/-- Explicit values of `montejanoColoring` on `C_6^1`: `(0, 0, 1, 1, 2, 2)`. -/
theorem montejanoColoring_six_one_table (ht : 2 ≤ 6) (heven : Even 6) :
    (fun i : Fin 6 ↦ (montejanoColoring 6 ht heven 1 ![i]).1) = ![0, 0, 1, 1, 2, 2] := by
  funext i
  rw [montejanoColoring_one]
  fin_cases i <;> rfl

/-- Explicit `6 × 6` table of `montejanoColoring` on `C_6^2`. -/
theorem montejanoColoring_six_two_table (ht : 2 ≤ 6) (heven : Even 6) :
    (fun r c : Fin 6 ↦ (montejanoColoring 6 ht heven 2 ![r, c]).1) =
      ![![0, 0, 3, 3, 6, 6],
        ![0, 0, 3, 3, 6, 6],
        ![1, 1, 4, 4, 7, 7],
        ![1, 1, 4, 4, 7, 7],
        ![2, 2, 5, 5, 8, 8],
        ![2, 2, 5, 5, 8, 8]] := by
  funext r c
  have hinit : Fin.init ![r, c] = ![r] := by
    ext j
    fin_cases j
    rfl
  rw [montejanoColoring_succ, hinit, montejanoColoring_one]
  fin_cases r <;> fin_cases c <;> rfl

private lemma add_mul_eq_add_mul_iff {q a b r k : ℕ} (ha : a < q) (hr : r < q) :
    a + q * b = r + q * k ↔ a = r ∧ b = k := by
  constructor
  · intro h
    have hq : 0 < q := lt_of_le_of_lt (Nat.zero_le a) ha
    have hmod : (a + q * b) % q = (r + q * k) % q := congrArg (· % q) h
    have hdiv : (a + q * b) / q = (r + q * k) / q := congrArg (· / q) h
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr] at hmod
    rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ha, zero_add,
      Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, zero_add] at hdiv
    exact ⟨hmod, hdiv⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- For every even `t ≥ 2`, `n : ℕ`, and color `i`, the color class `g_n⁻¹(i)` of
`montejanoColoring` has cardinality `2 ^ n`. -/
theorem card_colorClass_montejanoColoring {t : ℕ} (ht : 2 ≤ t) (heven : Even t) (n : ℕ)
    (i : Fin ((t / 2) ^ n)) :
    (colorClass (montejanoColoring t ht heven n) i).card = 2 ^ n := by
  induction n with
  | zero =>
    have huniv : colorClass (montejanoColoring t ht heven 0) i = Finset.univ := by
      ext x
      simp only [mem_colorClass, Finset.mem_univ, iff_true]
      apply Fin.ext
      have hi : i.1 < 1 := by simpa using i.2
      rw [montejanoColoring_zero]
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fun]
    simp
  | succ n ih =>
    set q : ℕ := (t / 2) ^ n
    have hq : 0 < q := pow_pos (by omega) n
    set r : ℕ := i.1 % q
    set k : ℕ := i.1 / q
    have hr : r < q := Nat.mod_lt _ hq
    have hk : k < t / 2 := by
      have hi : i.1 < q * (t / 2) := by simpa [q, pow_succ] using i.2
      exact Nat.div_lt_of_lt_mul hi
    have hi_eq : i.1 = r + q * k := (Nat.mod_add_div i.1 q).symm
    have ⟨m, hm⟩ := heven
    have hk20 : 2 * k < t := by omega
    have hk21 : 2 * k + 1 < t := by omega
    let z₀ : Fin t := ⟨2 * k, hk20⟩
    let z₁ : Fin t := ⟨2 * k + 1, hk21⟩
    have hzne : z₀ ≠ z₁ := by simp [z₀, z₁, Fin.ext_iff]
    have hdiv_iff : ∀ z : Fin t, z.1 / 2 = k ↔ z = z₀ ∨ z = z₁ := by
      intro z
      constructor
      · intro hz
        have hcases : z.1 = 2 * k ∨ z.1 = 2 * k + 1 := by omega
        rcases hcases with h | h <;> [left; right] <;> exact Fin.ext h
      · rintro (rfl | rfl) <;> dsimp [z₀, z₁] <;> omega
    let snocPair : (Fin n → Fin t) × Fin t → (Fin (n + 1) → Fin t) :=
      fun p ↦ Fin.snoc p.1 p.2
    have hsnoc_inj : Function.Injective snocPair := by
      intro p₁ p₂ hp
      apply Prod.ext
      · have h := congrArg Fin.init hp
        simpa [snocPair] using h
      · have h := congrFun hp (Fin.last n)
        simpa [snocPair] using h
    let S : Finset ((Fin n → Fin t) × Fin t) :=
      colorClass (montejanoColoring t ht heven n) ⟨r, hr⟩ ×ˢ {z₀, z₁}
    have hEq : colorClass (montejanoColoring t ht heven (n + 1)) i = S.image snocPair := by
      ext x
      simp only [mem_colorClass, Finset.mem_image, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.exists, S]
      constructor
      · intro hx
        refine ⟨Fin.init x, x (Fin.last n), ⟨?_, ?_⟩, Fin.snoc_init_self x⟩
        · have hxval : (montejanoColoring t ht heven (n + 1) x).1 = i.1 :=
            congrArg Fin.val hx
          rw [montejanoColoring_succ, hi_eq] at hxval
          have hpair := (add_mul_eq_add_mul_iff
            (montejanoColoring t ht heven n (Fin.init x)).2 hr).mp hxval
          exact Fin.ext hpair.1
        · have hxval : (montejanoColoring t ht heven (n + 1) x).1 = i.1 :=
            congrArg Fin.val hx
          rw [montejanoColoring_succ, hi_eq] at hxval
          have hpair := (add_mul_eq_add_mul_iff
            (montejanoColoring t ht heven n (Fin.init x)).2 hr).mp hxval
          exact (hdiv_iff (x (Fin.last n))).mp hpair.2
      · rintro ⟨y, z, ⟨hy, hz⟩, rfl⟩
        apply Fin.ext
        dsimp only [snocPair]
        rw [montejanoColoring_succ, Fin.init_snoc, Fin.snoc_last, hi_eq]
        have hyval : (montejanoColoring t ht heven n y).1 = r := congrArg Fin.val hy
        have hzval : z.1 / 2 = k := (hdiv_iff z).mpr hz
        rw [hyval, hzval]
    rw [hEq, Finset.card_image_of_injective _ hsnoc_inj, Finset.card_product, ih ⟨r, hr⟩,
      Finset.card_pair hzne, pow_succ]

/-- `montejanoColoring` is a balanced `(t / 2) ^ n`-coloring of `C_t^n` for every even `t ≥ 2`
and every `n : ℕ`. -/
theorem montejanoColoring_isBalanced {t : ℕ} (ht : 2 ≤ t) (heven : Even t) (n : ℕ) :
    IsBalancedColoring (montejanoColoring t ht heven n) := by
  rw [isBalancedColoring_iff]
  intro c₁ c₂
  rw [card_colorClass_montejanoColoring, card_colorClass_montejanoColoring]

private lemma coord_div_two_eq_of_geom {t : ℕ} (ht : 4 ≤ t) (heven : Even t) {u : Fin t → Fin t}
    (hu : (∀ i₁ i₂ : Fin t, u i₁ = u i₂) ∨
      (∀ i : Fin t, (u i : ℕ) = (i : ℕ)) ∨
      (∀ i : Fin t, (u i : ℕ) = t - 1 - (i : ℕ))) :
    (u ⟨0, by omega⟩).1 / 2 = (u ⟨1, by omega⟩).1 / 2 := by
  rcases hu with hconst | hid | hrev
  · rw [hconst ⟨0, by omega⟩ ⟨1, by omega⟩]
  · have h0 : (u ⟨0, by omega⟩ : ℕ) = 0 := by
      simpa using hid ⟨0, by omega⟩
    have h1 : (u ⟨1, by omega⟩ : ℕ) = 1 := by
      simpa using hid ⟨1, by omega⟩
    rw [h0, h1]
  · have h0 : (u ⟨0, by omega⟩ : ℕ) = t - 1 := by
      simpa using hrev ⟨0, by omega⟩
    have h1 : (u ⟨1, by omega⟩ : ℕ) = t - 1 - 1 := by
      simpa using hrev ⟨1, by omega⟩
    rw [h0, h1]
    obtain ⟨m, hm⟩ := heven
    omega

/-- Along any coordinate-wise geometric-line or constant sequence `v : Fin t → (Fin n → Fin t)` in
`C_t^n` (`n ≥ 1`, `t ≥ 4` even), `montejanoColoring` assigns the same color to `v 0` and `v 1`. -/
theorem montejanoColoring_eq_zero_one_of_geometricLine {t : ℕ} (ht : 4 ≤ t) (heven : Even t)
    {n : ℕ} (hn : 1 ≤ n) {v : Fin t → (Fin n → Fin t)}
    (hv : ∀ j : Fin n,
      (∀ i₁ i₂ : Fin t, v i₁ j = v i₂ j) ∨
      (∀ i : Fin t, (v i j : ℕ) = (i : ℕ)) ∨
      (∀ i : Fin t, (v i j : ℕ) = t - 1 - (i : ℕ))) :
    montejanoColoring t (by omega) heven n (v ⟨0, by omega⟩) =
      montejanoColoring t (by omega) heven n (v ⟨1, by omega⟩) := by
  induction n with
  | zero => exact absurd hn (by omega)
  | succ n ih =>
    apply Fin.ext
    rw [montejanoColoring_succ, montejanoColoring_succ]
    have hlast : (v ⟨0, by omega⟩ (Fin.last n)).1 / 2 =
        (v ⟨1, by omega⟩ (Fin.last n)).1 / 2 :=
      coord_div_two_eq_of_geom ht heven (hv (Fin.last n))
    have hinit : montejanoColoring t (by omega) heven n (Fin.init (v ⟨0, by omega⟩)) =
        montejanoColoring t (by omega) heven n (Fin.init (v ⟨1, by omega⟩)) := by
      cases n with
      | zero =>
        apply Fin.ext
        simp only [montejanoColoring_zero]
      | succ m =>
        exact ih (Nat.succ_pos m) fun j ↦ by
          simpa [Fin.init] using hv j.castSucc
    rw [hinit, hlast]

/-- For every even `t ≥ 4` and every `n : ℕ`, `montejanoColoring` is rainbow-free on `C_t^n`. -/
theorem montejanoColoring_isRainbowFree {t : ℕ} (ht : 4 ≤ t) (heven : Even t) (n : ℕ) :
    IsRainbowFree t n (montejanoColoring t (by omega) heven n) := by
  cases n with
  | zero => exact isRainbowFree_zero (by omega) _
  | succ n =>
    rw [isRainbowFree_iff]
    intro g hg hrain
    obtain ⟨v, hvinj, rfl, hv⟩ :=
      (isGeometricLine_iff_exists_seq (by omega)).mp (Combinatorics.mem_geometricLines.mp hg)
    have h01 : (⟨0, by omega⟩ : Fin t) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have hv01 : v ⟨0, by omega⟩ ≠ v ⟨1, by omega⟩ := fun h ↦ h01 (hvinj h)
    have heq := montejanoColoring_eq_zero_one_of_geometricLine ht heven (Nat.succ_pos n) hv
    have hv0mem : v ⟨0, by omega⟩ ∈ (Finset.univ.image v : Set (Fin (n + 1) → Fin t)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ _))
    have hv1mem : v ⟨1, by omega⟩ ∈ (Finset.univ.image v : Set (Fin (n + 1) → Fin t)) :=
      Finset.mem_coe.mpr (Finset.mem_image_of_mem v (Finset.mem_univ _))
    exact hv01 ((isRainbow_def _ _).mp hrain hv0mem hv1mem heq)

/-- For every even `t ≥ 4` and every `n : ℕ`, there exists a balanced `(t / 2) ^ n`-coloring of
`C_t^n` without rainbow geometric lines. -/
theorem exists_balanced_pow_div_two_rainbowFree_coloring {t : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (n : ℕ) :
    ∃ f : (Fin n → Fin t) → Fin ((t / 2) ^ n),
      IsBalancedColoring f ∧ IsRainbowFree t n f :=
  ⟨montejanoColoring t (by omega) heven n,
    montejanoColoring_isBalanced (by omega) heven n,
    montejanoColoring_isRainbowFree ht heven n⟩

/-- For every even `t ≥ 4` and every `n : ℕ`, there exists a balanced `(t / 2) ^ n`-coloring of
`C_t^n` with no rainbow combinatorial lines. -/
theorem exists_balanced_pow_div_two_no_rainbow_combinatorialLine {t : ℕ} (ht : 4 ≤ t)
    (heven : Even t) (n : ℕ) :
    ∃ f : (Fin n → Fin t) → Fin ((t / 2) ^ n),
      IsBalancedColoring f ∧ ∀ g ∈ combinatorialLines t n, ¬ IsRainbow f g := by
  obtain ⟨f, hbal, hrf⟩ := exists_balanced_pow_div_two_rainbowFree_coloring ht heven n
  exact ⟨f, hbal, hrf.no_rainbow_combinatorialLine⟩

/-- For every even `t ≥ 4` and arbitrary bounds `B, N : ℕ`, there exist `n ≥ N` and `k ≥ B`
admitting a balanced rainbow-free `k`-coloring of `C_t^n`. -/
theorem exists_large_balanced_rainbowFree_coloring {t : ℕ} (ht : 4 ≤ t) (heven : Even t)
    (B N : ℕ) :
    ∃ n ≥ N, ∃ k ≥ B, ∃ c : (Fin n → Fin t) → Fin k,
      IsBalancedColoring c ∧ IsRainbowFree t n c := by
  let n : ℕ := max N B
  have hk : B ≤ (t / 2) ^ n := by
    have h1 : B < 2 ^ n := lt_of_le_of_lt (le_max_right N B) Nat.lt_two_pow_self
    have h2 : 2 ^ n ≤ (t / 2) ^ n := Nat.pow_le_pow_left (by omega) n
    omega
  exact ⟨n, le_max_left _ _, (t / 2) ^ n, hk,
    montejanoColoring t (by omega) heven n,
    montejanoColoring_isBalanced (by omega) heven n,
    montejanoColoring_isRainbowFree ht heven n⟩

/-- For even `t ≥ 4`, no threshold pair `(B, N)` forces every balanced `k`-coloring (`k ≥ B`) of
`C_t^n` (`n ≥ N`) to contain a rainbow geometric line. -/
theorem not_exists_uniform_rainbow_threshold {t : ℕ} (ht : 4 ≤ t) (heven : Even t) :
    ¬ ∃ B N : ℕ, ∀ n ≥ N, ∀ k ≥ B, ∀ c : (Fin n → Fin t) → Fin k,
      IsBalancedColoring c → ¬ IsRainbowFree t n c := by
  rintro ⟨B, N, h⟩
  obtain ⟨n, hn, k, hk, c, hbal, hrf⟩ := exists_large_balanced_rainbowFree_coloring ht heven B N
  exact h n hn k hk c hbal hrf

end RecursiveColoring

/-! ### 2. Base-`t` Line-to-Arithmetic-Progression Bridge and van der Waerden Corollary -/

section BaseTBridge

/-- Recursive base-`t` digit evaluation `∑_{j = 0}^{n - 1} x_j t^j` on `C_t^n = (Fin n → Fin t)`. -/
def cubeDigitSum {t : ℕ} : ∀ {n : ℕ}, (Fin n → Fin t) → ℕ
  | 0, _ => 0
  | n + 1, x => cubeDigitSum (Fin.init x) + t ^ n * (x (Fin.last n)).1

/-- Value of `cubeDigitSum` in dimension `0`. -/
@[simp]
theorem cubeDigitSum_zero {t : ℕ} (x : Fin 0 → Fin t) :
    cubeDigitSum x = 0 := by
  rfl

/-- Recursive value of `cubeDigitSum` in dimension `n + 1`. -/
@[simp]
theorem cubeDigitSum_succ {t n : ℕ} (x : Fin (n + 1) → Fin t) :
    cubeDigitSum x = cubeDigitSum (Fin.init x) + t ^ n * (x (Fin.last n)).1 := by
  rfl

/-- One-indexed base-`t` encoding `C_t^n → [1, t ^ n]` defined by `1 + cubeDigitSum x`. -/
def cubeToIcc {t n : ℕ} (x : Fin n → Fin t) : ℕ :=
  1 + cubeDigitSum x

/-- Definitional unfolding of `cubeToIcc`. -/
lemma cubeToIcc_def {t n : ℕ} (x : Fin n → Fin t) :
    cubeToIcc x = 1 + cubeDigitSum x := by
  rfl

/-- Every point `x : Fin n → Fin t` satisfies `cubeDigitSum x < t ^ n`. -/
theorem cubeDigitSum_lt_pow {t n : ℕ} (x : Fin n → Fin t) :
    cubeDigitSum x < t ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cubeDigitSum_succ]
    have ha := ih (Fin.init x)
    have hb : (x (Fin.last n)).1 + 1 ≤ t := (x (Fin.last n)).2
    calc
      cubeDigitSum (Fin.init x) + t ^ n * (x (Fin.last n)).1
          < t ^ n + t ^ n * (x (Fin.last n)).1 := Nat.add_lt_add_right ha _
      _ = t ^ n * ((x (Fin.last n)).1 + 1) := by ring
      _ ≤ t ^ n * t := Nat.mul_le_mul_left _ hb
      _ = t ^ (n + 1) := (pow_succ t n).symm

/-- `cubeToIcc` maps every point of `C_t^n` into `Finset.Icc 1 (t ^ n)`. -/
theorem cubeToIcc_mem_Icc {t n : ℕ} (x : Fin n → Fin t) :
    cubeToIcc x ∈ Finset.Icc 1 (t ^ n) := by
  rw [Finset.mem_Icc, cubeToIcc_def]
  have hlt := cubeDigitSum_lt_pow x
  omega

/-- `cubeDigitSum` is injective on `Fin n → Fin t`. -/
theorem cubeDigitSum_injective {t n : ℕ} :
    Function.Injective (cubeDigitSum (t := t) (n := n)) := by
  induction n with
  | zero =>
    intro x y _
    exact Subsingleton.elim x y
  | succ n ih =>
    intro x y hxy
    rw [cubeDigitSum_succ, cubeDigitSum_succ] at hxy
    have hpair := (add_mul_eq_add_mul_iff
      (cubeDigitSum_lt_pow (Fin.init x))
      (cubeDigitSum_lt_pow (Fin.init y))).mp hxy
    have hinit : Fin.init x = Fin.init y := ih hpair.1
    have hlast : x (Fin.last n) = y (Fin.last n) := Fin.ext hpair.2
    rw [← Fin.snoc_init_self x, ← Fin.snoc_init_self y, hinit, hlast]

/-- `cubeToIcc` is injective on `Fin n → Fin t`. -/
theorem cubeToIcc_injective {t n : ℕ} :
    Function.Injective (cubeToIcc (t := t) (n := n)) := by
  intro x y hxy
  rw [cubeToIcc_def, cubeToIcc_def] at hxy
  exact cubeDigitSum_injective (Nat.add_left_cancel hxy)

/-- For `1 ≤ t`, `cubeToIcc` maps `C_t^n` bijectively onto `Finset.Icc 1 (t ^ n)`. -/
theorem image_univ_cubeToIcc {t n : ℕ} (ht : 1 ≤ t) :
    (Finset.univ : Finset (Fin n → Fin t)).image cubeToIcc = Finset.Icc 1 (t ^ n) := by
  apply Finset.eq_of_subset_of_card_le
  · intro m hm
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hm
    exact cubeToIcc_mem_Icc x
  · rw [Finset.card_image_of_injective _ cubeToIcc_injective, Finset.card_univ, Fintype.card_fun,
      Nat.card_Icc]
    simp only [Fintype.card_fin]
    have hpos : 1 ≤ t ^ n := Nat.one_le_pow n t ht
    omega

private def wordBase {t : ℕ} : ∀ {n : ℕ}, (Fin n → Bool ⊕ Fin t) → ℤ
  | 0, _ => 0
  | n + 1, w =>
    wordBase (Fin.init w) + (t : ℤ) ^ n *
      match w (Fin.last n) with
      | Sum.inl true => 0
      | Sum.inl false => (t : ℤ) - 1
      | Sum.inr c => (c.1 : ℤ)

private def wordStep {t : ℕ} : ∀ {n : ℕ}, (Fin n → Bool ⊕ Fin t) → ℤ
  | 0, _ => 0
  | n + 1, w =>
    wordStep (Fin.init w) +
      match w (Fin.last n) with
      | Sum.inl true => (t : ℤ) ^ n
      | Sum.inl false => -((t : ℤ) ^ n)
      | Sum.inr _ => 0

private lemma init_geometricLineOfWord {t n : ℕ} (w : Fin (n + 1) → Bool ⊕ Fin t) (i : Fin t) :
    Fin.init (Combinatorics.geometricLineOfWord w i) =
      Combinatorics.geometricLineOfWord (Fin.init w) i := by
  ext j
  simp [Fin.init, Combinatorics.geometricLineOfWord_def]

private lemma cubeDigitSum_geometricLineOfWord {t n : ℕ} (w : Fin n → Bool ⊕ Fin t) (i : Fin t) :
    (cubeDigitSum (Combinatorics.geometricLineOfWord w i) : ℤ) =
      wordBase w + (i.1 : ℤ) * wordStep w := by
  induction n with
  | zero => simp [wordBase, wordStep]
  | succ n ih =>
    rw [cubeDigitSum_succ, init_geometricLineOfWord]
    push_cast
    rw [ih (Fin.init w)]
    simp only [wordBase, wordStep, Combinatorics.geometricLineOfWord_def]
    rcases hw : w (Fin.last n) with (_ | _) | c
    · simp only [Fin.val_rev]
      have hi : i.1 < t := i.2
      have hsub : ((t - (i.1 + 1) : ℕ) : ℤ) = (t : ℤ) - 1 - (i.1 : ℤ) := by omega
      rw [hsub]
      ring
    · ring
    · ring

private lemma abs_wordStep_lt_pow {t n : ℕ} (ht : 2 ≤ t) (w : Fin n → Bool ⊕ Fin t) :
    |wordStep w| < (t : ℤ) ^ n := by
  induction n with
  | zero => simp [wordStep]
  | succ n ih =>
    have hih := ih (Fin.init w)
    have hpow : (0 : ℤ) < (t : ℤ) ^ n := pow_pos (by omega) n
    have ht2 : (2 : ℤ) * (t : ℤ) ^ n ≤ (t : ℤ) ^ (n + 1) := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_right (by omega) hpow.le
    rw [abs_lt] at hih ⊢
    simp only [wordStep]
    rcases w (Fin.last n) with (_ | _) | c <;> dsimp only <;> constructor <;> linarith

private lemma wordStep_ne_zero_of_isLeft {t n : ℕ} (ht : 2 ≤ t) {w : Fin n → Bool ⊕ Fin t}
    (hw : ∃ j, (w j).isLeft) :
    wordStep w ≠ 0 := by
  induction n with
  | zero =>
    obtain ⟨j, -⟩ := hw
    exact Fin.elim0 j
  | succ n ih =>
    have hlt := abs_wordStep_lt_pow ht (Fin.init w)
    rw [abs_lt] at hlt
    simp only [wordStep]
    rcases hlast : w (Fin.last n) with (_ | _) | c
    · dsimp only; intro h; linarith
    · dsimp only; intro h; linarith
    · dsimp only
      rw [add_zero]
      apply ih
      obtain ⟨j, hj⟩ := hw
      rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
      · exact ⟨j', hj⟩
      · rw [hlast] at hj
        simp at hj

private lemma wordStep_revGeometricWord {t n : ℕ} (w : Fin n → Bool ⊕ Fin t) :
    wordStep (Combinatorics.revGeometricWord w) = -wordStep w := by
  induction n with
  | zero => simp [wordStep]
  | succ n ih =>
    have hinit : Fin.init (Combinatorics.revGeometricWord w) =
        Combinatorics.revGeometricWord (Fin.init w) := by
      ext j
      simp [Fin.init, Combinatorics.revGeometricWord_def]
    simp only [wordStep, hinit, ih (Fin.init w), Combinatorics.revGeometricWord_def]
    rcases w (Fin.last n) with (_ | _) | c <;> simp <;> ring

private lemma image_cubeToIcc_word_of_pos {t n : ℕ} (ht : 2 ≤ t) {w : Fin n → Bool ⊕ Fin t}
    (hpos : 0 < wordStep w) :
    (Finset.univ.image (Combinatorics.geometricLineOfWord w)).image cubeToIcc ∈
      Finset.arithProgs (t ^ n) t := by
  let a : ℕ := cubeToIcc (Combinatorics.geometricLineOfWord w ⟨0, by omega⟩)
  let d : ℕ := (wordStep w).toNat
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hd_cast : (d : ℤ) = wordStep w := Int.toNat_of_nonneg hpos.le
  have hval : ∀ i : Fin t,
      cubeToIcc (Combinatorics.geometricLineOfWord w i) = a + i.1 * d := by
    intro i
    have hi := cubeDigitSum_geometricLineOfWord w i
    have h0 := cubeDigitSum_geometricLineOfWord w ⟨0, by omega⟩
    simp only [Nat.cast_zero, zero_mul, add_zero] at h0
    rw [← hd_cast] at hi
    have hcast :
        (cubeToIcc (Combinatorics.geometricLineOfWord w i) : ℤ) =
          (a : ℤ) + (i.1 : ℤ) * (d : ℤ) := by
      dsimp only [a]
      rw [cubeToIcc_def, cubeToIcc_def]
      push_cast
      linarith
    exact_mod_cast hcast
  have ha1 : 1 ≤ a := by
    dsimp [a, cubeToIcc]
    omega
  have hmax : a + (t - 1) * d ≤ t ^ n := by
    have hlast := hval ⟨t - 1, by omega⟩
    have hmem :=
      cubeToIcc_mem_Icc (Combinatorics.geometricLineOfWord w ⟨t - 1, by omega⟩)
    rw [Finset.mem_Icc] at hmem
    dsimp only at hlast
    omega
  rw [Finset.mem_arithProgs]
  refine ⟨by omega, a, d, ha1, hd, hmax, ?_⟩
  ext m
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_arithProg]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
    exact ⟨i.1, i.2, hval i⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨Combinatorics.geometricLineOfWord w ⟨k, hk⟩, ⟨⟨k, hk⟩, rfl⟩, hval ⟨k, hk⟩⟩

/-- For `t ≥ 2`, `cubeToIcc` maps every geometric line in `C_t^n` to a nonconstant `t`-term
arithmetic progression in `[1, t ^ n]`. -/
theorem image_cubeToIcc_mem_arithProgs_of_isGeometricLine {t n : ℕ} (ht : 2 ≤ t)
    {g : Finset (Fin n → Fin t)} (hg : g ∈ Combinatorics.geometricLines t n) :
    g.image cubeToIcc ∈ Finset.arithProgs (t ^ n) t := by
  obtain ⟨w, hw, rfl⟩ :=
    (Combinatorics.isGeometricLine_iff_exists_word ht).mp (Combinatorics.mem_geometricLines.mp hg)
  have hne := wordStep_ne_zero_of_isLeft ht hw
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have himg :
        Finset.univ.image (Combinatorics.geometricLineOfWord (Combinatorics.revGeometricWord w)) =
          Finset.univ.image (Combinatorics.geometricLineOfWord w) :=
      ((Combinatorics.image_geometricLineOfWord_eq_iff ht hw).mpr (Or.inr rfl)).symm
    rw [← himg]
    apply image_cubeToIcc_word_of_pos ht
    rw [wordStep_revGeometricWord]
    omega
  · exact image_cubeToIcc_word_of_pos ht hpos

/-- For `t ≥ 2`, `cubeToIcc` maps every combinatorial line in `C_t^n` to a nonconstant `t`-term
arithmetic progression in `[1, t ^ n]`. -/
theorem image_cubeToIcc_mem_arithProgs_of_isCombinatorialLine {t n : ℕ} (ht : 2 ≤ t)
    {g : Finset (Fin n → Fin t)} (hg : g ∈ combinatorialLines t n) :
    g.image cubeToIcc ∈ Finset.arithProgs (t ^ n) t :=
  image_cubeToIcc_mem_arithProgs_of_isGeometricLine ht
    (combinatorialLines_subset_geometricLines t n hg)

/-- **Van der Waerden's theorem deduced from Hales–Jewett**: for every `t ≥ 1` and `k ≥ 1`,
every `k`-coloring of `[1, N]` with `N ≥ t ^ HJ(t, k)` contains a monochromatic nonconstant
`t`-term arithmetic progression. -/
theorem vanDerWaerden_of_halesJewett {t k : ℕ} (ht : 1 ≤ t) (hk : 1 ≤ k) :
    1 ≤ t ^ halesJewettNumber t k ∧
      ∀ N ≥ t ^ halesJewettNumber t k, ∀ C : ℕ → Fin k,
        ∃ Q ∈ Finset.arithProgs N t, IsMonochromatic C Q := by
  refine ⟨Nat.one_le_pow _ _ ht, fun N hN C ↦ ?_⟩
  by_cases ht1 : t = 1
  · subst ht1
    refine ⟨Finset.arithProg 1 1 1, ?_, isMonochromatic_iff.mpr ⟨C 1, fun x hx ↦ ?_⟩⟩
    · rw [Finset.mem_arithProgs]
      exact ⟨le_rfl, 1, 1, le_rfl, le_rfl, by simpa using hN, rfl⟩
    · rw [Finset.arithProg_one, Finset.mem_singleton] at hx
      rw [hx]
  · have ht2 : 2 ≤ t := by omega
    let n : ℕ := halesJewettNumber t k
    obtain ⟨_, hHJ⟩ := halesJewett_theorem ht hk
    obtain ⟨l, c, hl⟩ := hHJ n le_rfl (fun x ↦ C (cubeToIcc x))
    let g : Finset (Fin n → Fin t) := Finset.univ.image l
    have hg : g ∈ combinatorialLines t n :=
      mem_combinatorialLines.mpr (isCombinatorialLine_iff.mpr ⟨l, rfl⟩)
    have hQ : g.image cubeToIcc ∈ Finset.arithProgs (t ^ n) t :=
      image_cubeToIcc_mem_arithProgs_of_isCombinatorialLine ht2 hg
    have hQN : g.image cubeToIcc ∈ Finset.arithProgs N t := by
      rcases Finset.mem_arithProgs.mp hQ with ⟨ht', a, d, ha, hd, hle, hEq⟩
      exact Finset.mem_arithProgs.mpr ⟨ht', a, d, ha, hd, hle.trans hN, hEq⟩
    refine ⟨g.image cubeToIcc, hQN, isMonochromatic_iff.mpr ⟨c, fun m hm ↦ ?_⟩⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact hl i

end BaseTBridge

end Papers.arxiv_2403_13726
