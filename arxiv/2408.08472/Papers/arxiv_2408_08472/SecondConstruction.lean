module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Jedwab, Thomas Pender, "Two
   constructions of quaternary Legendre pairs of even length", arXiv:2408.08472,
   https://arxiv.org/abs/2408.08472, DOI: https://doi.org/10.5070/c65265417. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2408_08472.Background
public import «Papers».arxiv_2408_08472.GoethalsSeidel

/-!
# The Second Construction: Gray Map, Whiteman Sequences, and Theorem 2

This module formalizes Section 4 (`\label{sec: second construction}`, `lines 539–1216`) and
Theorem 2 (`\label{thm:main2}`, `lines 191–194`) of Jedwab and Pender, *Two constructions of
quaternary Legendre pairs of even length* (`main.tex`,
`arXiv:2408.08472`), excluding Section 4.2 (`\label{subsec:gs}`), which is formalized in
`Papers.«arxiv-2408.08472».GoethalsSeidel`:

1. **Gray-map characterization and length-`10` amicable set (`prop_gray`, `\label{prop:gray}`,
   `ex_amicable_set`, `\label{ex: amicable set}`)**: characterizes when
   $(\mathcal{L}(w, x), \mathcal{L}(y, z))$ is a quaternary Legendre pair in terms of amicability
   and $R_w(u) + R_x(u) + R_y(u) + R_z(u) = -4$ ($u \neq 0$), and verifies the length-`10`
   amicable set realizing Example 2.
2. **First Whiteman binary construction (`whitemanSeqW`, `whitemanSeqX`, `prop_W1`,
   `\label{prop:W1}`, `ex_lemma_one`, `\label{ex: lemma one}`)**: constructs symmetric binary
   sequences $w, x$ of length $2p$ from length-$p$ Goethals–Seidel sequences $(a, b)$ when $p$ is
   an odd prime and $2p - 1$ is a prime power, proving $R_w(p) + R_x(p) = 4 - 4p$ and
   $R_w(u) + R_x(u) = 0$ for $u \notin \{0, p\}$, together with the explicit length-`26` example
   for $p = 13$.
3. **Second Whiteman binary construction (`whitemanSeqY`, `prop_W2`, `\label{prop:W2}`)**:
   constructs a binary sequence $y$ of length $2p$ from the quadratic character on $\mathbb{F}_p$
   for any odd prime $p$, proving $R_y(p) = 2p - 4$ and $R_y(u) = -2$ for $u \notin \{0, p\}$.
4. **Main Theorem 2 (`thm_main2`, `\label{thm:main2}`), length-`26` example (`ex_lemma_two`,
   `\label{ex: lemma two}`), compression property (`thm_main2_compression`,
   `\eqref{eqn:compression}`), and Table 2 (`table_main2_isLegendrePair`, `\label{table: main2}`)**:
   combines `prop_gray`, `ob_symamic`, `prop_W1`, and `prop_W2` to produce a quaternary Legendre
   pair $(\mathcal{L}(w, x), y)$ of length $2p$ with $y$ binary whenever $p$ is an odd prime and
   $2p - 1$ is a prime power, verifies the Kotsireas–Winterhof compression property
   $a_k + a_{k+p} = (1 + i)\delta_{k,0}$, and certifies all five even lengths $N \le 40$ in Table 2.

## Main declarations

- `Papers.«arxiv-2408.08472».prop_gray`.
- `Papers.«arxiv-2408.08472».exAmicableSeqW`,
  `Papers.«arxiv-2408.08472».exAmicableSeqX`,
  `Papers.«arxiv-2408.08472».exAmicableSeqY`,
  `Papers.«arxiv-2408.08472».exAmicableSeqZ`,
  `Papers.«arxiv-2408.08472».ex_amicable_set`.
- `Papers.«arxiv-2408.08472».whitemanSeqW`,
  `Papers.«arxiv-2408.08472».whitemanSeqX`,
  `Papers.«arxiv-2408.08472».prop_W1`,
  `Papers.«arxiv-2408.08472».exLemmaOneSeqW`,
  `Papers.«arxiv-2408.08472».exLemmaOneSeqX`,
  `Papers.«arxiv-2408.08472».ex_lemma_one`.
- `Papers.«arxiv-2408.08472».whitemanSeqY`,
  `Papers.«arxiv-2408.08472».prop_W2`.
- `Papers.«arxiv-2408.08472».thm_main2`,
  `Papers.«arxiv-2408.08472».exLemmaTwoSeqC`,
  `Papers.«arxiv-2408.08472».exLemmaTwoSeqY`,
  `Papers.«arxiv-2408.08472».exLemmaTwoSeqA`,
  `Papers.«arxiv-2408.08472».ex_lemma_two`,
  `Papers.«arxiv-2408.08472».thm_main2_compression`.
- `Papers.«arxiv-2408.08472».tableMain2SeqA6`,
  `Papers.«arxiv-2408.08472».tableMain2SeqB6`,
  `Papers.«arxiv-2408.08472».tableMain2SeqA10`,
  `Papers.«arxiv-2408.08472».tableMain2SeqB10`,
  `Papers.«arxiv-2408.08472».tableMain2SeqA14`,
  `Papers.«arxiv-2408.08472».tableMain2SeqB14`,
  `Papers.«arxiv-2408.08472».tableMain2SeqA26`,
  `Papers.«arxiv-2408.08472».tableMain2SeqB26`,
  `Papers.«arxiv-2408.08472».tableMain2SeqA38`,
  `Papers.«arxiv-2408.08472».tableMain2SeqB38`,
  `Papers.«arxiv-2408.08472».table_main2_isLegendrePair`.

## Source correspondence

`main.tex` (`lines 191–194` and `539–1216`):
- `\label{prop:gray}` (`lines 551–558`): `Papers.«arxiv-2408.08472».prop_gray`.
- `\label{ex: amicable set}` (`lines 560–573`):
  `Papers.«arxiv-2408.08472».exAmicableSeqW`,
  `exAmicableSeqX`, `exAmicableSeqY`, `exAmicableSeqZ`, and `ex_amicable_set`.
- `\label{prop:W1}` and `\label{subsec:W1}` (`lines 579–588`, `1004–1066`):
  `Papers.«arxiv-2408.08472».whitemanSeqW`, `whitemanSeqX`, and `prop_W1`.
- `\label{ex: lemma one}` (`lines 1068–1076`):
  `Papers.«arxiv-2408.08472».exLemmaOneSeqW`,
  `exLemmaOneSeqX`, and `ex_lemma_one`.
- `\label{prop:W2}` and `\label{subsec:W2}` (`lines 590–599`, `1081–1122`):
  `Papers.«arxiv-2408.08472».whitemanSeqY` and `prop_W2`.
- `\label{thm:main2}` (`lines 191–194`, `601–616`):
  `Papers.«arxiv-2408.08472».thm_main2`.
- `\label{ex: lemma two}` (`lines 1124–1143`):
  `Papers.«arxiv-2408.08472».exLemmaTwoSeqC`,
  `exLemmaTwoSeqY`, `exLemmaTwoSeqA`, and `ex_lemma_two`.
- `\eqref{eqn:compression}` (`lines 1146–1182`):
  `Papers.«arxiv-2408.08472».thm_main2_compression`.
- `\label{table: main2}` (`lines 1184–1216`):
  `Papers.«arxiv-2408.08472».tableMain2SeqA6`..`tableMain2SeqB38` and
  `table_main2_isLegendrePair`.
-/

@[expose] public section

namespace Papers.arxiv_2408_08472

/-! ### 1. Gray-Map Characterization (`\label{prop:gray}`) and Amicable Example -/

section GrayMapProp

/-- **Proposition (`\label{prop:gray}`)**: for binary sequences `w, x, y, z` of the same length `N`,
$(\mathcal{L}(w, x), \mathcal{L}(y, z))$ is a quaternary Legendre pair if and only if $(w, x)$ and
$(y, z)$ form an amicable set and $R_w(u) + R_x(u) + R_y(u) + R_z(u) = -4$ for every nonzero shift
`u` (`u.val ≠ 0`). -/
theorem prop_gray {N : ℕ} {w x y z : Fin N → ℂ}
    (hw : Combinatorics.IsBinarySeq w) (hx : Combinatorics.IsBinarySeq x)
    (hy : Combinatorics.IsBinarySeq y) (hz : Combinatorics.IsBinarySeq z) :
    Combinatorics.IsLegendrePair (Combinatorics.grayPairSeq w x) (Combinatorics.grayPairSeq y z) ↔
      Combinatorics.IsAmicableSet w x y z ∧
        ∀ u : Fin N, u.val ≠ 0 →
          Combinatorics.periodicAutocorr w u + Combinatorics.periodicAutocorr x u +
            Combinatorics.periodicAutocorr y u + Combinatorics.periodicAutocorr z u = -4 :=
  Combinatorics.isLegendrePair_grayPairSeq_iff hw hx hy hz

/-- Integer vector `(1, -1, -1, 1, 1, 1, 1, 1, -1, -1)` for `exAmicableSeqW`. -/
def exAmicableWInt : Fin 10 → ℤ := ![1, -1, -1, 1, 1, 1, 1, 1, -1, -1]
/-- Integer vector `(-1, -1, 1, -1, 1, 1, 1, -1, 1, -1)` for `exAmicableSeqX`. -/
def exAmicableXInt : Fin 10 → ℤ := ![-1, -1, 1, -1, 1, 1, 1, -1, 1, -1]
/-- Integer vector `(-1, -1, 1, 1, -1, 1, -1, 1, 1, -1)` for `exAmicableSeqY`. -/
def exAmicableYInt : Fin 10 → ℤ := ![-1, -1, 1, 1, -1, 1, -1, 1, 1, -1]

/-- First length-`10` binary sequence `(+--+++++--)` of Example `\label{ex: amicable set}`. -/
def exAmicableSeqW : Fin 10 → ℂ := (Int.cast : ℤ → ℂ) ∘ exAmicableWInt

/-- Second length-`10` binary sequence `(--+-+++-+-)` of Example `\label{ex: amicable set}`. -/
def exAmicableSeqX : Fin 10 → ℂ := (Int.cast : ℤ → ℂ) ∘ exAmicableXInt

/-- Third length-`10` binary sequence `(--++-+-++-)` of Example `\label{ex: amicable set}`. -/
def exAmicableSeqY : Fin 10 → ℂ := (Int.cast : ℤ → ℂ) ∘ exAmicableYInt

/-- Fourth length-`10` binary sequence `(--++-+-++-)` of Example `\label{ex: amicable set}`. -/
def exAmicableSeqZ : Fin 10 → ℂ := (Int.cast : ℤ → ℂ) ∘ exAmicableYInt

private lemma isBinarySeq_comp_intCast {N : ℕ} (v : Fin N → ℤ)
    (hv : ∀ k : Fin N, v k = 1 ∨ v k = -1) :
    Combinatorics.IsBinarySeq ((Int.cast : ℤ → ℂ) ∘ v) := by
  intro k
  rcases hv k with h | h <;> simp [h]

/-- **Example (`\label{ex: amicable set}`)**: `(exAmicableSeqW, exAmicableSeqX)` and
`(exAmicableSeqY, exAmicableSeqZ)` are binary sequences forming an amicable set whose Gray-map
images recover `(exampleTwoSeqA, exampleTwoSeqB)` and whose periodic autocorrelations sum to `-4`
at every nonzero shift. -/
theorem ex_amicable_set :
    Combinatorics.IsBinarySeq exAmicableSeqW ∧
      Combinatorics.IsBinarySeq exAmicableSeqX ∧
      Combinatorics.IsBinarySeq exAmicableSeqY ∧
      Combinatorics.IsBinarySeq exAmicableSeqZ ∧
      Combinatorics.grayPairSeq exAmicableSeqW exAmicableSeqX = exampleTwoSeqA ∧
      Combinatorics.grayPairSeq exAmicableSeqY exAmicableSeqZ = exampleTwoSeqB ∧
      Combinatorics.IsAmicableSet exAmicableSeqW exAmicableSeqX exAmicableSeqY exAmicableSeqZ ∧
      (∀ u : Fin 10, u.val ≠ 0 →
        Combinatorics.periodicAutocorr exAmicableSeqW u +
          Combinatorics.periodicAutocorr exAmicableSeqX u +
          Combinatorics.periodicAutocorr exAmicableSeqY u +
          Combinatorics.periodicAutocorr exAmicableSeqZ u = -4) ∧
      Combinatorics.IsLegendrePair
        (Combinatorics.grayPairSeq exAmicableSeqW exAmicableSeqX)
        (Combinatorics.grayPairSeq exAmicableSeqY exAmicableSeqZ) := by
  have hw : Combinatorics.IsBinarySeq exAmicableSeqW :=
    isBinarySeq_comp_intCast exAmicableWInt
      (fun k ↦ by revert k; decide : ∀ k : Fin 10, exAmicableWInt k = 1 ∨ exAmicableWInt k = -1)
  have hx : Combinatorics.IsBinarySeq exAmicableSeqX :=
    isBinarySeq_comp_intCast exAmicableXInt
      (fun k ↦ by revert k; decide : ∀ k : Fin 10, exAmicableXInt k = 1 ∨ exAmicableXInt k = -1)
  have hy : Combinatorics.IsBinarySeq exAmicableSeqY :=
    isBinarySeq_comp_intCast exAmicableYInt
      (fun k ↦ by revert k; decide : ∀ k : Fin 10, exAmicableYInt k = 1 ∨ exAmicableYInt k = -1)
  have hz : Combinatorics.IsBinarySeq exAmicableSeqZ := hy
  have hGrayWX : Combinatorics.grayPairSeq exAmicableSeqW exAmicableSeqX = exampleTwoSeqA := by
    ext k
    fin_cases k <;>
      simp [Combinatorics.grayPairSeq_apply, exAmicableSeqW, exAmicableSeqX,
        exAmicableWInt, exAmicableXInt, exampleTwoSeqA_def, GaussianInt.toComplex] <;>
      ring
  have hGrayYZ : Combinatorics.grayPairSeq exAmicableSeqY exAmicableSeqZ = exampleTwoSeqB := by
    rw [exAmicableSeqZ, ← exAmicableSeqY, Combinatorics.grayPairSeq_self]
    ext k
    fin_cases k <;>
      simp [exAmicableSeqY, exAmicableYInt, exampleTwoSeqB_def, GaussianInt.toComplex]
  have hAmic : Combinatorics.IsAmicableSet
      exAmicableSeqW exAmicableSeqX exAmicableSeqY exAmicableSeqZ :=
    (Combinatorics.isAmicableSet_comp_intCast
      exAmicableWInt exAmicableXInt exAmicableYInt exAmicableYInt).mpr (by decide)
  have hSum : ∀ u : Fin 10, u.val ≠ 0 →
      Combinatorics.periodicAutocorr exAmicableSeqW u +
        Combinatorics.periodicAutocorr exAmicableSeqX u +
        Combinatorics.periodicAutocorr exAmicableSeqY u +
        Combinatorics.periodicAutocorr exAmicableSeqZ u = -4 := by
    intro u hu
    have hZ : Combinatorics.periodicAutocorr exAmicableWInt u +
        Combinatorics.periodicAutocorr exAmicableXInt u +
        Combinatorics.periodicAutocorr exAmicableYInt u +
        Combinatorics.periodicAutocorr exAmicableYInt u = -4 := by
      revert u hu; decide
    have hC := congrArg (Int.cast : ℤ → ℂ) hZ
    simpa [Combinatorics.periodicAutocorr_eq_sum, exAmicableSeqW, exAmicableSeqX,
      exAmicableSeqY, exAmicableSeqZ] using hC
  exact ⟨hw, hx, hy, hz, hGrayWX, hGrayYZ, hAmic, hSum,
    (prop_gray hw hx hy hz).mpr ⟨hAmic, hSum⟩⟩

end GrayMapProp

/-! ### 2. Modular Arithmetic Helpers on `Fin (2 * p)` -/

section ModHelpers

/-- Reduction modulo `p` from `Fin (2 * p)` to `Fin p`. -/
def idxMod (p : ℕ) [NeZero p] (k : Fin (2 * p)) : Fin p :=
  ⟨k.val % p, Nat.mod_lt _ (NeZero.pos p)⟩

private lemma idxMod_zero (p : ℕ) [NeZero p] : idxMod p 0 = 0 := by
  ext; simp [idxMod]

private lemma idxMod_half (p : ℕ) [NeZero p] :
    idxMod p ⟨p, by have := NeZero.pos p; omega⟩ = 0 := by
  ext; simp [idxMod]

private lemma idxMod_eq_zero_iff (p : ℕ) [NeZero p] (k : Fin (2 * p)) :
    idxMod p k = 0 ↔ k.val = 0 ∨ k.val = p := by
  rw [Fin.ext_iff]
  simp only [idxMod, Fin.val_zero, ← Nat.dvd_iff_mod_eq_zero]
  have hk := k.isLt
  have hp := NeZero.pos p
  refine ⟨fun hd ↦ ?_, ?_⟩
  · rcases hd with ⟨m, hm⟩
    rcases m with _ | _ | m
    · left; omega
    · right; omega
    · exfalso; nlinarith
  · rintro (h0 | hp_eq)
    · rw [h0]; exact dvd_zero p
    · rw [hp_eq]

private lemma idxMod_add (p : ℕ) [NeZero p] (k u : Fin (2 * p)) :
    idxMod p (k + u) = idxMod p k + idxMod p u := by
  ext
  simp only [idxMod, Fin.val_add]
  rw [Nat.mod_mod_of_dvd (k.val + u.val) (dvd_mul_left p 2), Nat.add_mod]

private lemma idxMod_neg (p : ℕ) [NeZero p] (k : Fin (2 * p)) :
    idxMod p (-k) = -idxMod p k := by
  rw [eq_neg_iff_add_eq_zero, ← idxMod_add, neg_add_cancel, idxMod_zero]

private lemma sum_fin_two_mul_comp_idxMod {M : Type*} [AddCommMonoid M]
    (p : ℕ) [NeZero p] (f : Fin p → M) :
    ∑ k : Fin (2 * p), f (idxMod p k) = ∑ j : Fin p, (f j + f j) := by
  rw [← Equiv.sum_comp finProdFinEquiv (fun x ↦ f (idxMod p x)), Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have h0 : ∀ j : Fin p, idxMod p (finProdFinEquiv (0, j)) = j := by
    intro j; ext; simp [idxMod, finProdFinEquiv, Nat.mod_eq_of_lt j.isLt]
  have h1 : ∀ j : Fin p, idxMod p (finProdFinEquiv (1, j)) = j := by
    intro j; ext; simp [idxMod, finProdFinEquiv, Nat.mod_eq_of_lt j.isLt]
  simp_rw [h0, h1, Finset.sum_add_distrib]

private lemma neg_one_pow_mod_two (n : ℕ) : (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n % 2) := by
  conv_lhs => rw [← Nat.div_add_mod n 2]
  rw [pow_add, pow_mul]
  norm_num

private lemma neg_one_pow_fin_add (p : ℕ) (k u : Fin (2 * p)) :
    (-1 : ℂ) ^ (k + u).val = (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ u.val := by
  rw [Fin.val_add, neg_one_pow_mod_two ((k.val + u.val) % (2 * p)),
    Nat.mod_mod_of_dvd (k.val + u.val) (dvd_mul_right 2 p), ← neg_one_pow_mod_two, pow_add]

private lemma neg_one_pow_fin_neg (p : ℕ) [NeZero p] (k : Fin (2 * p)) :
    (-1 : ℂ) ^ (-k).val = (-1 : ℂ) ^ k.val := by
  have hmul : (-1 : ℂ) ^ (-k).val * (-1 : ℂ) ^ k.val = (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val := by
    rw [← neg_one_pow_fin_add]
    have h0 : (-k + k).val = 0 := congrArg Fin.val (neg_add_cancel k)
    rw [h0]
    simp only [pow_zero, ← pow_add, ← two_mul, pow_mul]
    norm_num
  exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num)) hmul

private lemma neg_one_pow_odd {p : ℕ} (hp : Odd p) : (-1 : ℂ) ^ p = -1 :=
  hp.neg_one_pow

private lemma periodicAutocorr_mod_seq (p : ℕ) [NeZero p] (f : Fin p → ℂ)
    (hf_real : ∀ j : Fin p, star (f j) = f j) (u : Fin (2 * p)) :
    Combinatorics.periodicAutocorr
      (fun k : Fin (2 * p) ↦ (-1 : ℂ) ^ k.val * f (idxMod p k)) u =
      2 * (-1 : ℂ) ^ u.val * Combinatorics.periodicAutocorr f (idxMod p u) := by
  simp only [Combinatorics.periodicAutocorr_eq_sum, star_mul]
  have hterm : ∀ k : Fin (2 * p),
      (-1 : ℂ) ^ k.val * f (idxMod p k) *
        (star (f (idxMod p (k + u))) * star ((-1 : ℂ) ^ (k + u).val)) =
      (-1 : ℂ) ^ u.val * (f (idxMod p k) * star (f (idxMod p k + idxMod p u))) := by
    intro k
    have hstar : star ((-1 : ℂ) ^ (k + u).val) = (-1 : ℂ) ^ (k + u).val := by simp
    rw [idxMod_add, hf_real, hstar, neg_one_pow_fin_add]
    have hsq : (-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    calc (-1 : ℂ) ^ k.val * f (idxMod p k) *
          (f (idxMod p k + idxMod p u) * ((-1 : ℂ) ^ k.val * (-1 : ℂ) ^ u.val))
      _ = ((-1 : ℂ) ^ k.val * (-1 : ℂ) ^ k.val) * (-1 : ℂ) ^ u.val *
            (f (idxMod p k) * f (idxMod p k + idxMod p u)) := by ring
      _ = (-1 : ℂ) ^ u.val * (f (idxMod p k) * f (idxMod p k + idxMod p u)) := by
          rw [hsq, one_mul]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_fin_two_mul_comp_idxMod p (fun j ↦ f j * star (f (j + idxMod p u))),
    Finset.sum_add_distrib, ← two_mul]
  ring

end ModHelpers

/-! ### 3. First Whiteman Construction (`\label{prop:W1}` and `\label{ex: lemma one}`) -/

section WhitemanOne

/-- The length-`2p` binary sequence $w$ constructed in `\eqref{eqn:wdefn}` from a length-`p`
ternary sequence $a$ with $a_0 = 0$: $w_0 = w_p = 1$ and $w_k = (-1)^k a_{k \bmod p}$
otherwise. -/
def whitemanSeqW (p : ℕ) [NeZero p] (a : Fin p → ℂ) : Fin (2 * p) → ℂ :=
  fun k ↦ if k.val = 0 ∨ k.val = p then 1 else (-1 : ℂ) ^ k.val * a (idxMod p k)

/-- The length-`2p` binary sequence $x$ constructed in `\eqref{eqn:xdefn}` from a length-`p`
binary sequence $b$: $x_k = (-1)^k b_{k \bmod p}$. -/
def whitemanSeqX (p : ℕ) [NeZero p] (b : Fin p → ℂ) : Fin (2 * p) → ℂ :=
  fun k ↦ (-1 : ℂ) ^ k.val * b (idxMod p k)

private lemma isBinarySeq_whitemanSeqW {p : ℕ} [NeZero p] {a : Fin p → ℂ}
    (ha_tern : Combinatorics.IsTernarySeq a) (ha_nz : ∀ j : Fin p, j.val ≠ 0 → a j ≠ 0) :
    Combinatorics.IsBinarySeq (whitemanSeqW p a) := by
  intro k
  simp only [whitemanSeqW]
  split_ifs with hk
  · exact Or.inl rfl
  · have hj0 : (idxMod p k).val ≠ 0 := by
      intro h0
      exact hk ((idxMod_eq_zero_iff p k).mp (Fin.ext h0))
    have haj : a (idxMod p k) = 1 ∨ a (idxMod p k) = -1 := by
      rcases ha_tern (idxMod p k) with h | h | h
      · exact Or.inl h
      · exact False.elim (ha_nz _ hj0 h)
      · exact Or.inr h
    rcases neg_one_pow_eq_or ℂ k.val with h1 | h1 <;> rcases haj with h2 | h2
    · left; rw [h1, h2]; ring
    · right; rw [h1, h2]; ring
    · right; rw [h1, h2]; ring
    · left; rw [h1, h2]; ring

private lemma isBinarySeq_whitemanSeqX {p : ℕ} [NeZero p] {b : Fin p → ℂ}
    (hb_tern : Combinatorics.IsTernarySeq b) (hb_nz : ∀ j : Fin p, b j ≠ 0) :
    Combinatorics.IsBinarySeq (whitemanSeqX p b) := by
  intro k
  simp only [whitemanSeqX]
  have hbj : b (idxMod p k) = 1 ∨ b (idxMod p k) = -1 := by
    rcases hb_tern (idxMod p k) with h | h | h
    · exact Or.inl h
    · exact False.elim (hb_nz _ h)
    · exact Or.inr h
  rcases neg_one_pow_eq_or ℂ k.val with h1 | h1 <;> rcases hbj with h2 | h2
  · left; rw [h1, h2]; ring
  · right; rw [h1, h2]; ring
  · right; rw [h1, h2]; ring
  · left; rw [h1, h2]; ring

private lemma isSymmetricSeq_whitemanSeqW {p : ℕ} [NeZero p] {a : Fin p → ℂ}
    (ha_symm : Combinatorics.IsSymmetricSeq a) :
    Combinatorics.IsSymmetricSeq (whitemanSeqW p a) := by
  intro k hk
  have hp := NeZero.pos p
  have hneg_val : (-k).val = 2 * p - k.val := by
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]
  simp only [whitemanSeqW]
  by_cases hkp : k.val = p
  · have hnegp : (-k).val = p := by omega
    simp [hkp, hnegp]
  · have hneg_not : ¬((-k).val = 0 ∨ (-k).val = p) := by omega
    have hk_not : ¬(k.val = 0 ∨ k.val = p) := by omega
    have hj_ne : (idxMod p k).val ≠ 0 := by
      intro h0
      exact hk_not ((idxMod_eq_zero_iff p k).mp (Fin.ext h0))
    simp only [hneg_not, hk_not, ↓reduceIte, idxMod_neg, neg_one_pow_fin_neg,
      ha_symm (idxMod p k) hj_ne]

private lemma isSymmetricSeq_whitemanSeqX {p : ℕ} [NeZero p] {b : Fin p → ℂ}
    (hb_symm : Combinatorics.IsSymmetricSeq b) :
    Combinatorics.IsSymmetricSeq (whitemanSeqX p b) := by
  intro k hk
  simp only [whitemanSeqX, idxMod_neg, neg_one_pow_fin_neg]
  by_cases hj : (idxMod p k).val = 0
  · have hj0 : idxMod p k = 0 := Fin.ext hj
    simp [hj0]
  · rw [hb_symm (idxMod p k) hj]

private lemma periodicAutocorr_whitemanSeqX {p : ℕ} [NeZero p] {b : Fin p → ℂ}
    (hb_tern : Combinatorics.IsTernarySeq b) (u : Fin (2 * p)) :
    Combinatorics.periodicAutocorr (whitemanSeqX p b) u =
      2 * (-1 : ℂ) ^ u.val * Combinatorics.periodicAutocorr b (idxMod p u) :=
  periodicAutocorr_mod_seq p b hb_tern.star_eq u

private lemma periodicAutocorr_whitemanSeqW {p : ℕ} [NeZero p] (hp_odd : Odd p)
    {a : Fin p → ℂ} (ha_tern : Combinatorics.IsTernarySeq a) (ha0 : a 0 = 0)
    {u : Fin (2 * p)} (hu : u.val ≠ 0) :
    Combinatorics.periodicAutocorr (whitemanSeqW p a) u =
      2 * (-1 : ℂ) ^ u.val * Combinatorics.periodicAutocorr a (idxMod p u) +
        if u.val = p then 2 else 0 := by
  have hp := NeZero.pos p
  let w₀ : Fin (2 * p) → ℂ := fun k ↦ (-1 : ℂ) ^ k.val * a (idxMod p k)
  let δ : Fin (2 * p) → ℂ := fun k ↦ if k.val = 0 ∨ k.val = p then 1 else 0
  let mid : Fin (2 * p) := ⟨p, by omega⟩
  have hw_eq : ∀ k : Fin (2 * p), whitemanSeqW p a k = w₀ k + δ k := by
    intro k
    simp only [whitemanSeqW, w₀, δ]
    split_ifs with hk
    · have hj0 : idxMod p k = 0 := (idxMod_eq_zero_iff p k).mpr hk
      simp [hj0, ha0]
    · ring
  have hw₀_star : ∀ k : Fin (2 * p), star (w₀ k) = w₀ k := by
    intro k; simp [w₀, ha_tern.star_eq]
  have hδ_star : ∀ k : Fin (2 * p), star (δ k) = δ k := by
    intro k; simp only [δ]; split_ifs <;> simp
  have hw₀_zero : w₀ 0 = 0 := by simp [w₀, idxMod_zero, ha0]
  have hw₀_mid : w₀ mid = 0 := by simp [w₀, mid, idxMod_half, ha0]
  have hw₀_shift_mid : ∀ v : Fin (2 * p), w₀ (mid + v) = -w₀ v := by
    intro v
    have hidx : idxMod p (mid + v) = idxMod p v := by
      rw [idxMod_add]
      simp [mid, idxMod_half]
    simp only [w₀, neg_one_pow_fin_add, mid, neg_one_pow_odd hp_odd, hidx]
    ring
  rw [Combinatorics.periodicAutocorr_eq_sum]
  have hexp : ∀ k : Fin (2 * p),
      whitemanSeqW p a k * star (whitemanSeqW p a (k + u)) =
        w₀ k * star (w₀ (k + u)) + δ k * w₀ (k + u) + w₀ k * δ (k + u) + δ k * δ (k + u) := by
    intro k
    rw [hw_eq k, hw_eq (k + u), star_add, hw₀_star (k + u), hδ_star (k + u)]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hsum1 : ∑ k : Fin (2 * p), w₀ k * star (w₀ (k + u)) =
      2 * (-1 : ℂ) ^ u.val * Combinatorics.periodicAutocorr a (idxMod p u) :=
    periodicAutocorr_mod_seq p a ha_tern.star_eq u
  have hsum_δ : ∀ g : Fin (2 * p) → ℂ, ∑ k : Fin (2 * p), δ k * g k = g 0 + g mid := by
    intro g
    have h0ne : (0 : Fin (2 * p)) ≠ mid := Fin.ne_of_val_ne (by simp [mid]; omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * p))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ mid⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase mid, δ k * g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase] at hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
      have hkp : k.val ≠ p := fun h ↦ hk.1 (Fin.ext h)
      simp only [δ, hk0, hkp, or_self, ↓reduceIte, zero_mul]
    have hδ0 : δ 0 * g 0 = g 0 := by simp [δ]
    have hδm : δ mid * g mid = g mid := by simp [δ, mid]
    rw [hrest, add_zero, hδ0, hδm]
  have hsum2 : ∑ k : Fin (2 * p), δ k * w₀ (k + u) = 0 := by
    rw [hsum_δ (fun k ↦ w₀ (k + u)), zero_add, hw₀_shift_mid, add_neg_cancel]
  have hsum3 : ∑ k : Fin (2 * p), w₀ k * δ (k + u) = 0 := by
    rw [← Equiv.sum_comp (Equiv.subRight u) (fun k ↦ w₀ k * δ (k + u))]
    simp only [Equiv.subRight_apply, sub_add_cancel, mul_comm (w₀ _)]
    rw [hsum_δ (fun k ↦ w₀ (k - u))]
    simp_rw [sub_eq_add_neg]
    rw [zero_add, hw₀_shift_mid, add_neg_cancel]
  have hsum4 : ∑ k : Fin (2 * p), δ k * δ (k + u) = if u.val = p then 2 else 0 := by
    rw [hsum_δ (fun k ↦ δ (k + u)), zero_add]
    by_cases hup : u.val = p
    · have hu_eq : u = mid := Fin.ext hup
      have hmid2 : mid + u = 0 := by
        rw [hu_eq]
        ext
        simp [mid, Fin.val_add, ← two_mul]
      have hδu : δ u = 1 := by simp [δ, hup]
      have hδ0 : δ (mid + u) = 1 := by simp [hmid2, δ]
      rw [hδu, hδ0]
      simp only [hup, ↓reduceIte]
      ring
    · have h1 : ¬(u.val = 0 ∨ u.val = p) := by omega
      have h2 : ¬((mid + u).val = 0 ∨ (mid + u).val = p) := by
        have hval : (mid + u).val = if p + u.val < 2 * p then p + u.val else u.val - p := by
          simp only [mid, Fin.val_add]
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        split_ifs at hval <;> omega
      have hδu : δ u = 0 := by simp only [δ, h1, ↓reduceIte]
      have hδmu : δ (mid + u) = 0 := by simp only [δ, h2, ↓reduceIte]
      rw [hδu, hδmu]
      simp only [hup, ↓reduceIte, add_zero]
  rw [hsum1, hsum2, hsum3, hsum4]
  ring

/-- **Proposition (`\label{prop:W1}`)**: if $p$ is an odd prime for which $2p - 1$ is a prime power,
then there exist symmetric binary sequences $w$ and $x$ of length $2p$ such that
$R_w(p) + R_x(p) = 4 - 4p$ and $R_w(u) + R_x(u) = 0$ for all $u \notin \{0, p\}$. -/
theorem prop_W1 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hq : IsPrimePow (2 * p - 1)) :
    ∃ w x : Fin (2 * p) → ℂ,
      Combinatorics.IsBinarySeq w ∧
      Combinatorics.IsBinarySeq x ∧
      Combinatorics.IsSymmetricSeq w ∧
      Combinatorics.IsSymmetricSeq x ∧
      (∀ u : Fin (2 * p), u.val ≠ 0 →
        Combinatorics.periodicAutocorr w u + Combinatorics.periodicAutocorr x u =
          if u.val = p then 4 - 4 * (p : ℂ) else 0) := by
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hodd_p : Odd p := hp.odd_of_ne_two hp_odd
  have hq1 : (2 * p - 1) % 4 = 1 := by obtain ⟨m, hm⟩ := hodd_p; omega
  have hlen : (1 + (2 * p - 1)) / 2 = p := by omega
  have : NeZero ((1 + (2 * p - 1)) / 2) := ⟨by omega⟩
  obtain ⟨a₀, b₀, ha_tern₀, hb_tern₀, ha_symm₀, hb_symm₀, hab_comp₀, ha0₀, ha_nz₀, hb_nz₀⟩ :=
    res_gs_of_isPrimePow hq hq1
  let e : Fin p ≃ Fin ((1 + (2 * p - 1)) / 2) := finCongr hlen.symm
  let a : Fin p → ℂ := a₀ ∘ e
  let b : Fin p → ℂ := b₀ ∘ e
  have ha_tern : Combinatorics.IsTernarySeq a := fun j ↦ ha_tern₀ (e j)
  have hb_tern : Combinatorics.IsTernarySeq b := fun j ↦ hb_tern₀ (e j)
  have ha_symm : Combinatorics.IsSymmetricSeq a := by
    intro j hj
    have hneg : e (-j) = -e j := by
      ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_neg', hlen]
    simp only [a, Function.comp_apply, hneg]
    exact ha_symm₀ (e j) (by simpa [e] using hj)
  have hb_symm : Combinatorics.IsSymmetricSeq b := by
    intro j hj
    have hneg : e (-j) = -e j := by
      ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_neg', hlen]
    simp only [b, Function.comp_apply, hneg]
    exact hb_symm₀ (e j) (by simpa [e] using hj)
  have ha0 : a 0 = 0 := by
    have he0 : e 0 = 0 := by ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_zero]
    simp only [a, Function.comp_apply, he0, ha0₀]
  have ha_nz : ∀ j : Fin p, j.val ≠ 0 → a j ≠ 0 := fun j hj ↦ ha_nz₀ (e j) (by simpa [e] using hj)
  have hb_nz : ∀ j : Fin p, b j ≠ 0 := fun j ↦ hb_nz₀ (e j)
  have hab_comp : Combinatorics.IsComplementaryPair a b := by
    rw [Combinatorics.isComplementaryPair_iff] at hab_comp₀ ⊢
    intro j hj
    have hsum := hab_comp₀ (e j) (by simpa [e] using hj)
    simp only [Combinatorics.periodicAutocorr_eq_sum, a, b, Function.comp_apply] at hsum ⊢
    have hadd : ∀ k : Fin p, e (k + j) = e k + e j := by
      intro k; ext; simp only [e, finCongr_apply, Fin.val_cast, Fin.val_add, hlen]
    simp_rw [hadd]
    rw [← Finset.sum_add_distrib] at hsum ⊢
    exact (Equiv.sum_comp e (fun x ↦ a₀ x * star (a₀ (x + e j)) + b₀ x * star (b₀ (x + e j)))).trans
      hsum
  refine ⟨whitemanSeqW p a, whitemanSeqX p b,
    isBinarySeq_whitemanSeqW ha_tern ha_nz,
    isBinarySeq_whitemanSeqX hb_tern hb_nz,
    isSymmetricSeq_whitemanSeqW ha_symm,
    isSymmetricSeq_whitemanSeqX hb_symm, ?_⟩
  intro u hu
  rw [periodicAutocorr_whitemanSeqW hodd_p ha_tern ha0 hu, periodicAutocorr_whitemanSeqX hb_tern u]
  by_cases hup : u.val = p
  · have hidx0 : idxMod p u = 0 := (idxMod_eq_zero_iff p u).mpr (Or.inr hup)
    have hRa0 : Combinatorics.periodicAutocorr a 0 = (p : ℂ) - 1 := by
      rw [Combinatorics.periodicAutocorr_eq_sum]
      simp_rw [add_zero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin p), a j * star (a j) = (p : ℂ) - 1 := by
        have h1 : ∀ j ∈ Finset.univ.erase (0 : Fin p), a j * star (a j) = 1 := by
          intro j hj
          have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
          rcases ha_tern j with h | h | h
          · simp [h]
          · exact False.elim (ha_nz j hj0 h)
          · simp [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hp_pos, Nat.cast_one]
      rw [ha0, zero_mul, zero_add, hrest]
    have hRb0 : Combinatorics.periodicAutocorr b 0 = (p : ℂ) := by
      have hb_bin : Combinatorics.IsBinarySeq b := fun j ↦ by
        rcases hb_tern j with h | h | h
        · exact Or.inl h
        · exact False.elim (hb_nz j h)
        · exact Or.inr h
      rw [Combinatorics.periodicAutocorr_zero_of_isBinarySeq hb_bin, Fintype.card_fin]
    simp only [hup, ↓reduceIte, hidx0, hRa0, hRb0, neg_one_pow_odd hodd_p]
    ring
  · have hidx_ne : (idxMod p u).val ≠ 0 := by
      intro h0
      exact absurd ((idxMod_eq_zero_iff p u).mp (Fin.ext h0)) (by omega)
    have hcomp := Combinatorics.isComplementaryPair_iff.mp hab_comp (idxMod p u) hidx_ne
    simp only [hup, ↓reduceIte]
    calc 2 * (-1 : ℂ) ^ u.val * Combinatorics.periodicAutocorr a (idxMod p u) + 0 +
          2 * (-1 : ℂ) ^ u.val * Combinatorics.periodicAutocorr b (idxMod p u)
      _ = 2 * (-1 : ℂ) ^ u.val *
            (Combinatorics.periodicAutocorr a (idxMod p u) +
              Combinatorics.periodicAutocorr b (idxMod p u)) := by ring
      _ = 0 := by rw [hcomp, mul_zero]

/-- Integer vector for `exLemmaOneSeqW`. -/
def exLemmaOneWInt : Fin 26 → ℤ :=
  ![1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1]

/-- Integer vector for `exLemmaOneSeqX`. -/
def exLemmaOneXInt : Fin 26 → ℤ :=
  ![1, -1, -1, 1, -1, -1, -1, 1, 1, 1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, 1, -1, -1]

/-- First length-`26` symmetric binary sequence of Example `\label{ex: lemma one}` (`p = 13`). -/
def exLemmaOneSeqW : Fin 26 → ℂ := (Int.cast : ℤ → ℂ) ∘ exLemmaOneWInt

/-- Second length-`26` symmetric binary sequence of Example `\label{ex: lemma one}` (`p = 13`). -/
def exLemmaOneSeqX : Fin 26 → ℂ := (Int.cast : ℤ → ℂ) ∘ exLemmaOneXInt

/-- **Example (`\label{ex: lemma one}`)**: applying `whitemanSeqW` and `whitemanSeqX` with `p = 13`
to `exGSSeqA` and `exGSSeqB` produces `exLemmaOneSeqW` and `exLemmaOneSeqX`, which are symmetric
binary sequences satisfying `R_w(13) + R_x(13) = -48` and `R_w(u) + R_x(u) = 0` for
`u ∉ {0, 13}`. -/
theorem ex_lemma_one :
    whitemanSeqW 13 exGSSeqA = exLemmaOneSeqW ∧
      whitemanSeqX 13 exGSSeqB = exLemmaOneSeqX ∧
      Combinatorics.IsBinarySeq exLemmaOneSeqW ∧
      Combinatorics.IsBinarySeq exLemmaOneSeqX ∧
      Combinatorics.IsSymmetricSeq exLemmaOneSeqW ∧
      Combinatorics.IsSymmetricSeq exLemmaOneSeqX ∧
      (∀ u : Fin 26, u.val ≠ 0 →
        Combinatorics.periodicAutocorr exLemmaOneSeqW u +
          Combinatorics.periodicAutocorr exLemmaOneSeqX u =
            if u.val = 13 then -48 else 0) := by
  have hw_eq : whitemanSeqW 13 exGSSeqA = exLemmaOneSeqW := by
    ext k
    fin_cases k <;>
      simp [whitemanSeqW, idxMod, exGSSeqA, exGSSeqAInt, exLemmaOneSeqW, exLemmaOneWInt] <;>
      norm_num
  have hx_eq : whitemanSeqX 13 exGSSeqB = exLemmaOneSeqX := by
    ext k
    fin_cases k <;>
      simp [whitemanSeqX, idxMod, exGSSeqB, exGSSeqBInt, exLemmaOneSeqX, exLemmaOneXInt] <;>
      norm_num
  have hw_bin : Combinatorics.IsBinarySeq exLemmaOneSeqW :=
    isBinarySeq_comp_intCast exLemmaOneWInt
      (fun k ↦ by revert k; decide : ∀ k : Fin 26, exLemmaOneWInt k = 1 ∨ exLemmaOneWInt k = -1)
  have hx_bin : Combinatorics.IsBinarySeq exLemmaOneSeqX :=
    isBinarySeq_comp_intCast exLemmaOneXInt
      (fun k ↦ by revert k; decide : ∀ k : Fin 26, exLemmaOneXInt k = 1 ∨ exLemmaOneXInt k = -1)
  have hw_symm : Combinatorics.IsSymmetricSeq exLemmaOneSeqW := by
    intro k hk
    exact congrArg (Int.cast : ℤ → ℂ) (by revert k hk; decide : exLemmaOneWInt (-k) = _)
  have hx_symm : Combinatorics.IsSymmetricSeq exLemmaOneSeqX := by
    intro k hk
    exact congrArg (Int.cast : ℤ → ℂ) (by revert k hk; decide : exLemmaOneXInt (-k) = _)
  have hsum : ∀ u : Fin 26, u.val ≠ 0 →
      Combinatorics.periodicAutocorr exLemmaOneSeqW u +
        Combinatorics.periodicAutocorr exLemmaOneSeqX u =
          if u.val = 13 then -48 else 0 := by
    intro u hu
    have hZ : Combinatorics.periodicAutocorr exLemmaOneWInt u +
        Combinatorics.periodicAutocorr exLemmaOneXInt u = if u.val = 13 then -48 else 0 := by
      revert u hu; decide
    have hC := congrArg (Int.cast : ℤ → ℂ) hZ
    by_cases h13 : u.val = 13
    · simp only [h13, ↓reduceIte] at hC ⊢
      simpa [Combinatorics.periodicAutocorr_eq_sum, exLemmaOneSeqW, exLemmaOneSeqX] using hC
    · simp only [h13, ↓reduceIte] at hC ⊢
      simpa [Combinatorics.periodicAutocorr_eq_sum, exLemmaOneSeqW, exLemmaOneSeqX] using hC
  exact ⟨hw_eq, hx_eq, hw_bin, hx_bin, hw_symm, hx_symm, hsum⟩

end WhitemanOne

/-! ### 4. Second Whiteman Construction (`\label{prop:W2}`) -/

section WhitemanTwo

/-- The length-`2p` binary sequence $y$ constructed in `\eqref{eqn:ydefn}` for an odd prime $p$:
$y_0 = 1$, $y_p = -1$, and $y_k = \chi(k \bmod p)$ for $k \notin \{0, p\}$. -/
noncomputable def whitemanSeqY (p : ℕ) [Fact p.Prime] : Fin (2 * p) → ℂ :=
  fun k ↦ if k.val = 0 then 1
    else if k.val = p then -1
    else quadCharC (ZMod p) (k.val : ZMod p)

/-- **Proposition (`\label{prop:W2}`)**: for any odd prime $p$, `whitemanSeqY p` is a binary
sequence of length $2p$ satisfying $R_y(p) = 2p - 4$ and $R_y(u) = -2$ for all
$u \notin \{0, p\}$. -/
theorem prop_W2 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) [Fact p.Prime] :
    Combinatorics.IsBinarySeq (whitemanSeqY p) ∧
      ∀ u : Fin (2 * p), u.val ≠ 0 →
        Combinatorics.periodicAutocorr (whitemanSeqY p) u =
          if u.val = p then 2 * (p : ℂ) - 4 else -2 := by
  let _ : Field (ZMod p) := ZMod.instField p
  have hp_pos : 0 < p := hp.pos
  have : NeZero p := ⟨hp_pos.ne'⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp_odd
  let c : Fin p → ℂ := fun j ↦ quadCharC (ZMod p) (j.val : ZMod p)
  have hc0 : c 0 = 0 := by simp [c]
  have hc_bin : ∀ j : Fin p, j.val ≠ 0 → c j = 1 ∨ c j = -1 := by
    intro j hj
    apply quadCharC_eq_one_or_neg_one_of_ne_zero
    intro h0
    have hdvd : p ∣ j.val := (ZMod.natCast_eq_zero_iff j.val p).mp h0
    exact hj (Nat.eq_zero_of_dvd_of_lt hdvd j.isLt)
  have hc_star : ∀ j : Fin p, star (c j) = c j := fun j ↦ quadCharC_star (ZMod p) _
  have hc_mod : ∀ k : Fin (2 * p), quadCharC (ZMod p) (k.val : ZMod p) = c (idxMod p k) := by
    intro k
    simp only [c, idxMod, ZMod.natCast_mod]
  have hy_bin : Combinatorics.IsBinarySeq (whitemanSeqY p) := by
    intro k
    simp only [whitemanSeqY]
    split_ifs with h0 h1
    · exact Or.inl rfl
    · exact Or.inr rfl
    · rw [hc_mod]
      apply hc_bin
      intro hj0
      exact absurd ((idxMod_eq_zero_iff p k).mp (Fin.ext hj0)) (by omega)
  refine ⟨hy_bin, ?_⟩
  intro u hu
  let c₀ : Fin (2 * p) → ℂ := fun k ↦ c (idxMod p k)
  let δ' : Fin (2 * p) → ℂ := fun k ↦ if k.val = 0 then 1 else if k.val = p then -1 else 0
  let mid : Fin (2 * p) := ⟨p, by omega⟩
  have hy_eq : ∀ k : Fin (2 * p), whitemanSeqY p k = c₀ k + δ' k := by
    intro k
    simp only [whitemanSeqY, c₀, δ']
    split_ifs with h0 h1
    · have hj0 : idxMod p k = 0 := (idxMod_eq_zero_iff p k).mpr (Or.inl h0)
      simp [hj0, hc0]
    · have hj0 : idxMod p k = 0 := (idxMod_eq_zero_iff p k).mpr (Or.inr h1)
      simp [hj0, hc0]
    · rw [hc_mod]; ring
  have hc₀_star : ∀ k : Fin (2 * p), star (c₀ k) = c₀ k := fun k ↦ hc_star _
  have hδ'_star : ∀ k : Fin (2 * p), star (δ' k) = δ' k := by
    intro k; simp only [δ']; split_ifs <;> simp
  have hc₀_shift_mid : ∀ v : Fin (2 * p), c₀ (mid + v) = c₀ v := by
    intro v
    have hidx : idxMod p (mid + v) = idxMod p v := by
      rw [idxMod_add]; simp [mid, idxMod_half]
    simp [c₀, hidx]
  rw [Combinatorics.periodicAutocorr_eq_sum]
  have hexp : ∀ k : Fin (2 * p),
      whitemanSeqY p k * star (whitemanSeqY p (k + u)) =
        c₀ k * star (c₀ (k + u)) + δ' k * c₀ (k + u) + c₀ k * δ' (k + u) + δ' k * δ' (k + u) := by
    intro k
    rw [hy_eq k, hy_eq (k + u), star_add, hc₀_star (k + u), hδ'_star (k + u)]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have hsum1 : ∑ k : Fin (2 * p), c₀ k * star (c₀ (k + u)) =
      2 * Combinatorics.periodicAutocorr c (idxMod p u) := by
    simp_rw [c₀, idxMod_add, Combinatorics.periodicAutocorr_eq_sum]
    rw [sum_fin_two_mul_comp_idxMod p (fun j ↦ c j * star (c (j + idxMod p u))),
      Finset.sum_add_distrib, ← two_mul]
  have hsum_δ' : ∀ g : Fin (2 * p) → ℂ, ∑ k : Fin (2 * p), δ' k * g k = g 0 - g mid := by
    intro g
    have h0ne : (0 : Fin (2 * p)) ≠ mid := Fin.ne_of_val_ne (by simp [mid]; omega)
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (2 * p))),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h0ne.symm, Finset.mem_univ mid⟩)]
    have hrest : ∑ k ∈ (Finset.univ.erase 0).erase mid, δ' k * g k = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      simp only [Finset.mem_erase] at hk
      have hk0 : k.val ≠ 0 := fun h ↦ hk.2.1 (Fin.ext h)
      have hkp : k.val ≠ p := fun h ↦ hk.1 (Fin.ext h)
      simp only [δ', hk0, hkp, ↓reduceIte, zero_mul]
    have hδ0 : δ' 0 * g 0 = g 0 := by simp [δ']
    have hδm : δ' mid * g mid = -g mid := by simp [δ', mid, hp_pos.ne']
    rw [hrest, add_zero, hδ0, hδm, sub_eq_add_neg]
  have hsum2 : ∑ k : Fin (2 * p), δ' k * c₀ (k + u) = 0 := by
    rw [hsum_δ' (fun k ↦ c₀ (k + u)), zero_add, hc₀_shift_mid, sub_self]
  have hsum3 : ∑ k : Fin (2 * p), c₀ k * δ' (k + u) = 0 := by
    rw [← Equiv.sum_comp (Equiv.subRight u) (fun k ↦ c₀ k * δ' (k + u))]
    simp only [Equiv.subRight_apply, sub_add_cancel, mul_comm (c₀ _)]
    rw [hsum_δ' (fun k ↦ c₀ (k - u))]
    simp_rw [sub_eq_add_neg]
    rw [zero_add, hc₀_shift_mid, add_neg_cancel]
  have hsum4 : ∑ k : Fin (2 * p), δ' k * δ' (k + u) = if u.val = p then -2 else 0 := by
    rw [hsum_δ' (fun k ↦ δ' (k + u)), zero_add]
    by_cases hup : u.val = p
    · have hu_eq : u = mid := Fin.ext hup
      have hmid2 : mid + u = 0 := by rw [hu_eq]; ext; simp [mid, Fin.val_add, ← two_mul]
      have hδu : δ' u = -1 := by simp only [δ', hup, hp_pos.ne', ↓reduceIte]
      have hδ0 : δ' (mid + u) = 1 := by
        rw [hmid2]
        simp only [δ', Fin.val_zero, ↓reduceIte]
      rw [hδu, hδ0]
      simp only [hup, ↓reduceIte]
      ring
    · have h2 : (mid + u).val ≠ 0 ∧ (mid + u).val ≠ p := by
        have hval : (mid + u).val = if p + u.val < 2 * p then p + u.val else u.val - p := by
          simp only [mid, Fin.val_add]
          split_ifs with hlt
          · exact Nat.mod_eq_of_lt hlt
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
        split_ifs at hval <;> omega
      have hδu : δ' u = 0 := by simp only [δ', hu, hup, ↓reduceIte]
      have hδm : δ' (mid + u) = 0 := by simp only [δ', h2.1, h2.2, ↓reduceIte]
      rw [hδu, hδm]
      simp only [hup, ↓reduceIte, sub_self]
  rw [hsum1, hsum2, hsum3, hsum4]
  by_cases hup : u.val = p
  · have hidx0 : idxMod p u = 0 := (idxMod_eq_zero_iff p u).mpr (Or.inr hup)
    have hRc0 : Combinatorics.periodicAutocorr c 0 = (p : ℂ) - 1 := by
      rw [Combinatorics.periodicAutocorr_eq_sum]
      simp_rw [add_zero]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin p))]
      have hrest : ∑ j ∈ Finset.univ.erase (0 : Fin p), c j * star (c j) = (p : ℂ) - 1 := by
        have h1 : ∀ j ∈ Finset.univ.erase (0 : Fin p), c j * star (c j) = 1 := by
          intro j hj
          have hj0 : j.val ≠ 0 := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hj)
          rcases hc_bin j hj0 with h | h <;> simp [h]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_fin, nsmul_eq_mul, mul_one, Nat.cast_sub hp_pos, Nat.cast_one]
      rw [hc0, zero_mul, zero_add, hrest]
    simp only [hup, ↓reduceIte, hidx0, hRc0]
    ring
  · have hidx_ne : (idxMod p u).val ≠ 0 := by
      intro h0
      exact absurd ((idxMod_eq_zero_iff p u).mp (Fin.ext h0)) (by omega)
    have hRcu : Combinatorics.periodicAutocorr c (idxMod p u) = -1 := by
      rw [Combinatorics.periodicAutocorr_eq_sum]
      have hd_ne : (((idxMod p u).val : ZMod p)) ≠ 0 := by
        intro h0
        have hdvd : p ∣ (idxMod p u).val := (ZMod.natCast_eq_zero_iff _ p).mp h0
        exact hidx_ne (Nat.eq_zero_of_dvd_of_lt hdvd (idxMod p u).isLt)
      have hcast : ∀ j : Fin p,
          (((j + idxMod p u).val : ZMod p)) = (j.val : ZMod p) + ((idxMod p u).val : ZMod p) := by
        intro j; simp [Fin.val_add]
      have hsum_zmod : ∑ j : Fin p, c j * star (c (j + idxMod p u)) =
          ∑ x : ZMod p,
            quadCharC (ZMod p) x * quadCharC (ZMod p) (x + ((idxMod p u).val : ZMod p)) := by
        refine Fintype.sum_equiv (ZMod.finEquiv p) _ _ fun j ↦ ?_
        rw [hc_star]
        dsimp only [c]
        rw [hcast]
        rcases p with _ | n
        · exact False.elim (Nat.not_lt_zero _ hp_pos)
        · change quadCharC (ZMod (n + 1)) ((ZMod.finEquiv (n + 1) j).val : ZMod (n + 1)) *
              quadCharC (ZMod (n + 1))
                (((ZMod.finEquiv (n + 1) j).val : ZMod (n + 1)) +
                  ((idxMod (n + 1) u).val : ZMod (n + 1))) =
            quadCharC (ZMod (n + 1)) (ZMod.finEquiv (n + 1) j) *
              quadCharC (ZMod (n + 1))
                (ZMod.finEquiv (n + 1) j + ((idxMod (n + 1) u).val : ZMod (n + 1)))
          rw [ZMod.natCast_zmod_val]
      rw [hsum_zmod]
      exact prop_chiprops_mul_add (F := ZMod p) hchar hd_ne
    simp only [hup, ↓reduceIte, hRcu]
    ring

end WhitemanTwo

/-! ### 5. Main Theorem 2 (`\label{thm:main2}`), Example, Compression, and Table 2 -/

section MainTheoremTwo

/-- **Theorem 2 (`\label{thm:main2}`)**: suppose $p$ is an odd prime for which $2p - 1$ is a prime
power. Then there exists a quaternary Legendre pair $(a, b)$ of length $2p$ for which $b$ is
binary. -/
theorem thm_main2 {p : ℕ} (hp : Nat.Prime p) (hp_odd : p ≠ 2) (hq : IsPrimePow (2 * p - 1)) :
    ∃ a b : Fin (2 * p) → ℂ,
      Combinatorics.IsQuaternarySeq a ∧
      Combinatorics.IsBinarySeq b ∧
      Combinatorics.IsLegendrePair a b := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨w, x, hw_bin, hx_bin, hw_symm, hx_symm, hwx_sum⟩ := prop_W1 hp hp_odd hq
  obtain ⟨hy_bin, hy_sum⟩ := prop_W2 hp hp_odd
  refine ⟨Combinatorics.grayPairSeq w x, whitemanSeqY p,
    Combinatorics.isQuaternarySeq_grayPairSeq hw_bin hx_bin, hy_bin, ?_⟩
  rw [← Combinatorics.grayPairSeq_self (whitemanSeqY p)]
  refine (prop_gray hw_bin hx_bin hy_bin hy_bin).mpr ⟨?_, ?_⟩
  · exact Combinatorics.isAmicableSet_self_right_of_isSymmetricSeq hw_bin hx_bin hy_bin
      hw_symm hx_symm
  · intro u hu
    have h1 := hwx_sum u hu
    have h2 := hy_sum u hu
    by_cases hup : u.val = p
    · simp only [hup, ↓reduceIte] at h1 h2
      linear_combination h1 + 2 * h2
    · simp only [hup, ↓reduceIte] at h1 h2
      linear_combination h1 + 2 * h2

/-- Integer vector `(0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1)` for `exLemmaTwoSeqC`. -/
def exLemmaTwoCInt : Fin 13 → ℤ := ![0, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1]

/-- Integer vector for `exLemmaTwoSeqY`. -/
def exLemmaTwoYInt : Fin 26 → ℤ :=
  ![1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1, -1, 1, -1, 1, 1, -1, -1, -1, -1, 1, 1, -1, 1]

/-- Gaussian integer vector for `exLemmaTwoSeqA`. -/
def exLemmaTwoAGauss : Fin 26 → GaussianInt :=
  ![1, ⟨0, 1⟩, -1, 1, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, -1, 1, ⟨0, -1⟩,
    ⟨0, 1⟩, ⟨0, -1⟩, 1, -1, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, 1⟩, 1, -1, ⟨0, 1⟩]

/-- Length-`13` quadratic character sequence `(0+-++----++-+)` of Example
`\label{ex: lemma two}`. -/
def exLemmaTwoSeqC : Fin 13 → ℂ := (Int.cast : ℤ → ℂ) ∘ exLemmaTwoCInt

/-- Length-`26` binary sequence of Example `\label{ex: lemma two}` (`p = 13`). -/
def exLemmaTwoSeqY : Fin 26 → ℂ := (Int.cast : ℤ → ℂ) ∘ exLemmaTwoYInt

/-- Length-`26` quaternary sequence $\mathcal{L}(w, x)$ of Example `\label{ex: lemma two}`
(`p = 13`). -/
noncomputable def exLemmaTwoSeqA : Fin 26 → ℂ := GaussianInt.toComplex ∘ exLemmaTwoAGauss

section
set_option linter.concreteInstances false

/-- **Example (`\label{ex: lemma two}`)**: for `p = 13`, `whitemanSeqY 13` equals
`exLemmaTwoSeqY`, `grayPairSeq exLemmaOneSeqW exLemmaOneSeqX` equals `exLemmaTwoSeqA`, and
`(exLemmaTwoSeqA, exLemmaTwoSeqY)` is a quaternary Legendre pair of length `26`. -/
theorem ex_lemma_two [Fact (Nat.Prime 13)] :
    (∀ k : Fin 13, quadCharC (ZMod 13) (k.val : ZMod 13) = exLemmaTwoSeqC k) ∧
      whitemanSeqY 13 = exLemmaTwoSeqY ∧
      Combinatorics.grayPairSeq exLemmaOneSeqW exLemmaOneSeqX = exLemmaTwoSeqA ∧
      Combinatorics.IsLegendrePair exLemmaTwoSeqA exLemmaTwoSeqY := by
  let _ : Field (ZMod 13) := ZMod.instField 13
  have hc : ∀ k : Fin 13, quadCharC (ZMod 13) (k.val : ZMod 13) = exLemmaTwoSeqC k := by
    intro k
    have hZ : quadraticChar (ZMod 13) (k.val : ZMod 13) = exLemmaTwoCInt k := by
      fin_cases k <;> decide +revert
    simp [quadCharC_apply, exLemmaTwoSeqC, hZ]
  have hy : whitemanSeqY 13 = exLemmaTwoSeqY := by
    ext k
    dsimp only [whitemanSeqY]
    split_ifs with h0 h1
    · fin_cases k <;> simp_all [exLemmaTwoSeqY, exLemmaTwoYInt]
    · fin_cases k <;> simp_all [exLemmaTwoSeqY, exLemmaTwoYInt]
    · have hmod : (k.val : ZMod 13) = ((k.val % 13 : ℕ) : ZMod 13) := by
        rw [ZMod.natCast_mod]
      rw [hmod, hc ⟨k.val % 13, Nat.mod_lt _ (by decide)⟩]
      fin_cases k <;> simp_all [exLemmaTwoSeqC, exLemmaTwoCInt, exLemmaTwoSeqY, exLemmaTwoYInt]
  have ha : Combinatorics.grayPairSeq exLemmaOneSeqW exLemmaOneSeqX = exLemmaTwoSeqA := by
    ext k
    fin_cases k <;>
      simp [Combinatorics.grayPairSeq_apply, exLemmaOneSeqW, exLemmaOneSeqX,
        exLemmaOneWInt, exLemmaOneXInt, exLemmaTwoSeqA, exLemmaTwoAGauss,
        GaussianInt.toComplex] <;>
      ring
  have hlp : Combinatorics.IsLegendrePair exLemmaTwoSeqA exLemmaTwoSeqY := by
    have hY_gauss : exLemmaTwoSeqY =
        GaussianInt.toComplex ∘ (fun k ↦ (exLemmaTwoYInt k : GaussianInt)) := by
      ext k; simp [exLemmaTwoSeqY, GaussianInt.toComplex]
    rw [hY_gauss]
    exact (Combinatorics.isLegendrePair_comp_gaussianIntToComplex
      exLemmaTwoAGauss (fun k ↦ (exLemmaTwoYInt k : GaussianInt))).mpr (by decide)
  exact ⟨hc, hy, ha, hlp⟩

end

/-- **Kotsireas–Winterhof compression property (`\eqref{eqn:compression}`)**: for any odd `p`,
the quaternary sequence $a = \mathcal{L}(w, x)$ constructed from `whitemanSeqW p a₀` and
`whitemanSeqX p b₀` satisfies $a_0 + a_p = 1 + i$ and $a_k + a_{k+p} = 0$ for all $0 < k < p$. -/
theorem thm_main2_compression {p : ℕ} [NeZero p] (hp_odd : Odd p) (a₀ b₀ : Fin p → ℂ) :
    ∀ k : Fin p,
      Combinatorics.grayPairSeq (whitemanSeqW p a₀) (whitemanSeqX p b₀) ⟨k.val, by omega⟩ +
        Combinatorics.grayPairSeq (whitemanSeqW p a₀) (whitemanSeqX p b₀) ⟨k.val + p, by omega⟩ =
        if k.val = 0 then 1 + Complex.I else 0 := by
  intro k
  let seqA := Combinatorics.grayPairSeq (whitemanSeqW p a₀) (whitemanSeqX p b₀)
  have hp := NeZero.pos p
  let k₀ : Fin (2 * p) := ⟨k.val, by omega⟩
  let kp : Fin (2 * p) := ⟨k.val + p, by omega⟩
  change seqA k₀ + seqA kp = if k.val = 0 then 1 + Complex.I else 0
  have hmod₀ : idxMod p k₀ = k := by
    ext; simp [idxMod, k₀, Nat.mod_eq_of_lt k.isLt]
  have hmodp : idxMod p kp = k := by
    ext; simp [idxMod, kp, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  have hpowp : (-1 : ℂ) ^ (k.val + p) = -((-1 : ℂ) ^ k.val) := by
    rw [pow_add, neg_one_pow_odd hp_odd]; ring
  have hx_sum : whitemanSeqX p b₀ k₀ + whitemanSeqX p b₀ kp = 0 := by
    dsimp only [whitemanSeqX]
    rw [hmod₀, hmodp]
    dsimp only [k₀, kp]
    rw [hpowp]
    ring
  by_cases hk0 : k.val = 0
  · have hw0 : whitemanSeqW p a₀ k₀ = 1 := by simp [whitemanSeqW, k₀, hk0]
    have hwp : whitemanSeqW p a₀ kp = 1 := by simp [whitemanSeqW, kp, hk0]
    simp only [hk0, ↓reduceIte, seqA, Combinatorics.grayPairSeq_apply]
    linear_combination ((1 + Complex.I) / 2) * (hw0 + hwp) + ((1 - Complex.I) / 2) * hx_sum
  · have hkp_ne : k.val ≠ p := Nat.ne_of_lt k.isLt
    have hkp_add_ne0 : k.val + p ≠ 0 := by omega
    have hkp_add_nep : k.val + p ≠ p := by omega
    have hw_sum : whitemanSeqW p a₀ k₀ + whitemanSeqW p a₀ kp = 0 := by
      dsimp only [whitemanSeqW]
      rw [hmod₀, hmodp]
      dsimp only [k₀, kp]
      simp only [hk0, hkp_ne, hkp_add_ne0, hkp_add_nep, or_self, ↓reduceIte, hpowp]
      ring
    simp only [hk0, ↓reduceIte, seqA, Combinatorics.grayPairSeq_apply]
    linear_combination ((1 + Complex.I) / 2) * hw_sum + ((1 - Complex.I) / 2) * hx_sum

/-! ### 6. Table 2: Quaternary Legendre Pairs of Even Length `N ≤ 40` (`\label{table: main2}`) -/

section TableTwo

private def listAutocorrAux : List GaussianInt → List GaussianInt → GaussianInt → GaussianInt
  | x :: xs, y :: ys, acc => listAutocorrAux xs ys (acc + x * star y)
  | _, _, acc => acc

private def listAutocorr (xs : List GaussianInt) (u : ℕ) : GaussianInt :=
  listAutocorrAux xs (xs.drop u ++ xs.take u) 0

private lemma listAutocorrAux_eq_sum :
    ∀ (xs ys : List GaussianInt) (hlen : xs.length = ys.length) (acc : GaussianInt),
      listAutocorrAux xs ys acc =
        acc + ∑ i : Fin xs.length, xs[i.val]'i.isLt * star (ys[i.val]'(hlen ▸ i.isLt))
  | [], [], _, acc => by simp [listAutocorrAux]
  | x :: xs, y :: ys, hlen, acc => by
    have hlen' : xs.length = ys.length := Nat.succ.inj hlen
    rw [listAutocorrAux, listAutocorrAux_eq_sum xs ys hlen' (acc + x * star y)]
    simp only [List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, add_assoc]

private lemma getElem_drop_append_take (xs : List GaussianInt) (u i : ℕ)
    (hu : u < xs.length) (hi : i < xs.length)
    (hbound : i < (xs.drop u ++ xs.take u).length) :
    (xs.drop u ++ xs.take u)[i]'hbound =
      xs[(i + u) % xs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hu)) := by
  have hdrop : (xs.drop u).length = xs.length - u := List.length_drop
  by_cases hlt : i < (xs.drop u).length
  · rw [List.getElem_append_left hlt, List.getElem_drop]
    have hidx : u + i < xs.length := by omega
    congr 1
    rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
  · rw [List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_take]
    congr 1
    have hge : xs.length ≤ i + u := by omega
    have hmod : (i + u) % xs.length = i + u - xs.length := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma periodicAutocorr_eq_listAutocorr {N : ℕ} (a : Fin N → GaussianInt) (u : Fin N) :
    Combinatorics.periodicAutocorr a u = listAutocorr (List.ofFn a) u.val := by
  have : NeZero N := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt u.isLt)⟩
  have hlen :
      (List.ofFn a).length = ((List.ofFn a).drop u.val ++ (List.ofFn a).take u.val).length := by
    simp
  rw [listAutocorr, listAutocorrAux_eq_sum _ _ hlen 0, zero_add,
    Combinatorics.periodicAutocorr_eq_sum]
  refine (Fintype.sum_equiv (finCongr List.length_ofFn) _ _ fun i ↦ ?_).symm
  have hxi : (List.ofFn a)[i.val]'i.isLt = a (finCongr List.length_ofFn i) :=
    List.getElem_ofFn i.isLt
  have hyi : ((List.ofFn a).drop u.val ++ (List.ofFn a).take u.val)[i.val]'(hlen ▸ i.isLt) =
      a (finCongr List.length_ofFn i + u) := by
    rw [getElem_drop_append_take (List.ofFn a) u.val i.val (by rw [List.length_ofFn]; exact u.isLt)
      i.isLt, List.getElem_ofFn]
    congr 1
    ext
    simp [Fin.val_add, List.length_ofFn]
  rw [hxi, hyi]

private lemma isLegendrePair_of_listAutocorr {N : ℕ} (a b : Fin N → GaussianInt)
    (ha : ∀ x ∈ List.ofFn a, x = 1 ∨ x = ⟨0, 1⟩ ∨ x = -1 ∨ x = ⟨0, -1⟩)
    (hb : ∀ x ∈ List.ofFn b, x = 1 ∨ x = ⟨0, 1⟩ ∨ x = -1 ∨ x = ⟨0, -1⟩)
    (hcorr : ∀ u ∈ List.range N, u ≠ 0 →
      listAutocorr (List.ofFn a) u + listAutocorr (List.ofFn b) u = -2) :
    Combinatorics.IsLegendrePair (GaussianInt.toComplex ∘ a) (GaussianInt.toComplex ∘ b) := by
  rw [Combinatorics.isLegendrePair_comp_gaussianIntToComplex]
  refine ⟨fun k ↦ ha (a k) (List.mem_ofFn.mpr ⟨k, rfl⟩),
    fun k ↦ hb (b k) (List.mem_ofFn.mpr ⟨k, rfl⟩), fun u hu ↦ ?_⟩
  rw [periodicAutocorr_eq_listAutocorr a u, periodicAutocorr_eq_listAutocorr b u]
  exact hcorr u.val (List.mem_range.mpr u.isLt) hu

/-- Gaussian integer vector for `tableMain2SeqA6`. -/
def tableMain2GaussA6 : Fin 6 → GaussianInt := ![1, 1, -1, ⟨0, 1⟩, -1, 1]
/-- Gaussian integer vector for `tableMain2SeqB6`. -/
def tableMain2GaussB6 : Fin 6 → GaussianInt := ![1, 1, -1, -1, 1, -1]

/-- Gaussian integer vector for `tableMain2SeqA10`. -/
def tableMain2GaussA10 : Fin 10 → GaussianInt :=
  ![1, 1, ⟨0, 1⟩, ⟨0, -1⟩, -1, ⟨0, 1⟩, -1, ⟨0, -1⟩, ⟨0, 1⟩, 1]
/-- Gaussian integer vector for `tableMain2SeqB10`. -/
def tableMain2GaussB10 : Fin 10 → GaussianInt := ![1, 1, -1, -1, 1, -1, 1, -1, -1, 1]

/-- Gaussian integer vector for `tableMain2SeqA14`. -/
def tableMain2GaussA14 : Fin 14 → GaussianInt :=
  ![1, -1, -1, ⟨0, 1⟩, ⟨0, -1⟩, 1, 1, ⟨0, 1⟩, 1, 1, ⟨0, -1⟩, ⟨0, 1⟩, -1, -1]
/-- Gaussian integer vector for `tableMain2SeqB14`. -/
def tableMain2GaussB14 : Fin 14 → GaussianInt :=
  ![1, 1, 1, -1, 1, -1, -1, -1, 1, 1, -1, 1, -1, -1]

/-- Gaussian integer vector for `tableMain2SeqA38`. -/
def tableMain2GaussA38 : Fin 38 → GaussianInt :=
  ![1, ⟨0, 1⟩, ⟨0, 1⟩, -1, ⟨0, 1⟩, -1, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, 1, -1, ⟨0, -1⟩,
    ⟨0, 1⟩, ⟨0, 1⟩, 1, ⟨0, -1⟩, 1, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, 1, ⟨0, -1⟩,
    1, ⟨0, 1⟩, ⟨0, 1⟩, ⟨0, -1⟩, -1, 1, ⟨0, 1⟩, ⟨0, -1⟩, ⟨0, -1⟩, -1, ⟨0, 1⟩, -1, ⟨0, 1⟩, ⟨0, 1⟩]
/-- Gaussian integer vector for `tableMain2SeqB38`. -/
def tableMain2GaussB38 : Fin 38 → GaussianInt :=
  ![1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1,
    -1, 1, -1, -1, 1, 1, 1, 1, -1, 1, -1, 1, -1, -1, -1, -1, 1, 1, -1]

/-- First sequence of Table 2 for length `6` (`p = 3`). -/
noncomputable def tableMain2SeqA6 : Fin 6 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussA6
/-- Second sequence of Table 2 for length `6` (`p = 3`). -/
noncomputable def tableMain2SeqB6 : Fin 6 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussB6

/-- First sequence of Table 2 for length `10` (`p = 5`). -/
noncomputable def tableMain2SeqA10 : Fin 10 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussA10
/-- Second sequence of Table 2 for length `10` (`p = 5`). -/
noncomputable def tableMain2SeqB10 : Fin 10 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussB10

/-- First sequence of Table 2 for length `14` (`p = 7`). -/
noncomputable def tableMain2SeqA14 : Fin 14 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussA14
/-- Second sequence of Table 2 for length `14` (`p = 7`). -/
noncomputable def tableMain2SeqB14 : Fin 14 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussB14

/-- First sequence of Table 2 for length `26` (`p = 13`). -/
noncomputable def tableMain2SeqA26 : Fin 26 → ℂ := exLemmaTwoSeqA
/-- Second sequence of Table 2 for length `26` (`p = 13`). -/
noncomputable def tableMain2SeqB26 : Fin 26 → ℂ := exLemmaTwoSeqY

/-- First sequence of Table 2 for length `38` (`p = 19`). -/
noncomputable def tableMain2SeqA38 : Fin 38 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussA38
/-- Second sequence of Table 2 for length `38` (`p = 19`). -/
noncomputable def tableMain2SeqB38 : Fin 38 → ℂ := GaussianInt.toComplex ∘ tableMain2GaussB38

/-- **Table 2 (`\label{table: main2}`)**: explicit verification that all five sequence pairs of
even length `N ≤ 40` produced by Theorem 2 (`N = 6, 10, 14, 26, 38`) are quaternary Legendre
pairs. -/
theorem table_main2_isLegendrePair :
    Combinatorics.IsLegendrePair tableMain2SeqA6 tableMain2SeqB6 ∧
      Combinatorics.IsLegendrePair tableMain2SeqA10 tableMain2SeqB10 ∧
      Combinatorics.IsLegendrePair tableMain2SeqA14 tableMain2SeqB14 ∧
      Combinatorics.IsLegendrePair tableMain2SeqA26 tableMain2SeqB26 ∧
      Combinatorics.IsLegendrePair tableMain2SeqA38 tableMain2SeqB38 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  exact ⟨isLegendrePair_of_listAutocorr tableMain2GaussA6 tableMain2GaussB6
      (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr tableMain2GaussA10 tableMain2GaussB10
      (by decide) (by decide) (by decide),
    isLegendrePair_of_listAutocorr tableMain2GaussA14 tableMain2GaussB14
      (by decide) (by decide) (by decide),
    ex_lemma_two.2.2.2,
    isLegendrePair_of_listAutocorr tableMain2GaussA38 tableMain2GaussB38
      (by decide) (by decide) (by decide)⟩

end TableTwo

end MainTheoremTwo

end Papers.arxiv_2408_08472
