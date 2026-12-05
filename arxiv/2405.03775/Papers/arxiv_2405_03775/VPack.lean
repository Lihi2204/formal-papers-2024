module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuangyi Chen, Yue Ju, Zhongwen Zhu, Ashish
   Khisti, "Secure Inference for Vertically Partitioned Data Using Multiparty Homomorphic
   Encryption", arXiv:2405.03775, https://arxiv.org/abs/2405.03775. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_03775/README.md.
-/

public import Papers.arxiv_2405_03775.SetupAndEval
public import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# V-Pack, Encrypted Concatenation, and End-to-End Vertical Inference (`arXiv:2405.03775`, §IV-B)

This module formalizes the `V-Pack` vertical-partition packing scheme, encrypted concatenation via
secure aggregation, client-identity permutation invariance, and end-to-end secure inference with
target-key distributed decryption from Section IV-B of `arXiv:2405.03775` (`main.tex:347-418`).

## Main definitions

* `Papers.arxiv_2405_03775.VerticalPartition`: non-overlapping vertical column partition of
  `Fin F_W` across `N` clients, together with `VerticalPartition.ofBoundaries` matching the
  contiguous column-index specification `c = {c_0, ..., c_{N-1}}` of `main.tex:409`.
* `Papers.arxiv_2405_03775.zeroPadSlice`: client-local zero-padding of a vertically partitioned
  feature matrix `X : Matrix (Fin F_H) (Fin F_W) R` to full sample shape.
* `Papers.arxiv_2405_03775.flattenMatrixHom`, `Papers.arxiv_2405_03775.fcPackHom`,
  `Papers.arxiv_2405_03775.borderPadHom`, `Papers.arxiv_2405_03775.convPackHom`,
  `Papers.arxiv_2405_03775.packToRing`: additive packing maps for fully-connected and
  convolutional layers, plus embedding into `CiphertextRing n q`.

## Main results

* `Papers.arxiv_2405_03775.VerticalPartition.cols_disjoint`,
  `Papers.arxiv_2405_03775.VerticalPartition.biUnion_cols`,
  `Papers.arxiv_2405_03775.VerticalPartition.ofBoundaries_owner_eq_iff`: partition disjointness,
  coverage, and exact contiguous interval ownership `[c_i, c_{i+1})`.
* `Papers.arxiv_2405_03775.sum_zeroPadSlice`: summing zero-padded client slices reconstructs the
  complete feature matrix `X`.
* `Papers.arxiv_2405_03775.zeroPadSlice_congr_on_client`: client `i`'s zero-padded matrix
  depends only on its own columns.
* `Papers.arxiv_2405_03775.sum_vPack`, `Papers.arxiv_2405_03775.sum_fcPack`,
  `Papers.arxiv_2405_03775.sum_convPack`: additive concatenation for general, fully-connected,
  and convolutional `V-Pack` encodings.
* `Papers.arxiv_2405_03775.decPhase_encryptedConcatenation`,
  `Papers.arxiv_2405_03775.encryptedConcatenation_perm_invariant`: encrypted concatenation via
  ciphertext summation and client-identity permutation invariance (`main.tex:159, 352, 412`).
* `Papers.arxiv_2405_03775.endToEnd_vertical_inference_affine`,
  `Papers.arxiv_2405_03775.endToEnd_vertical_inference_quadratic`: end-to-end correctness of
  setup, `V-Pack`, encrypted concatenation, encrypted linear/polynomial inference, collective
  public-key switching, and coordinator decryption (`main.tex:414-418`).
-/

public section

namespace Papers.arxiv_2405_03775

open Cslib Cslib.Crypto

/-! ### Vertical Column Partition and Zero-Padding (`main.tex:407-410`) -/

/-- A non-overlapping vertical partition of `F_W` feature columns across `N` clients, assigning
each column `j : Fin F_W` to its unique owning client `owner j : Fin N` (`main.tex:409`). -/
@[ext]
structure VerticalPartition (F_W N : ℕ) where
  /-- Unique client holding column `j`. -/
  owner : Fin F_W → Fin N

namespace VerticalPartition

/-- The set of column indices owned by client `i`. -/
@[expose] def cols {F_W N : ℕ} (P : VerticalPartition F_W N) (i : Fin N) : Finset (Fin F_W) :=
  Finset.univ.filter fun j => P.owner j = i

/-- Distinct clients own disjoint column index sets (no overlap, `main.tex:409`). -/
theorem cols_disjoint {F_W N : ℕ} (P : VerticalPartition F_W N) {i k : Fin N} (hik : i ≠ k) :
    Disjoint (P.cols i) (P.cols k) := by
  rw [Finset.disjoint_left]
  intro j hji hjk
  simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and] at hji hjk
  exact hik (hji.symm.trans hjk)

/-- The clients' column sets cover all `F_W` columns of the complete sample. -/
theorem biUnion_cols {F_W N : ℕ} (P : VerticalPartition F_W N) :
    Finset.univ.biUnion P.cols = Finset.univ := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, cols, Finset.mem_filter, iff_true]
  exact ⟨P.owner j, rfl⟩

/-- Construct a contiguous column partition from monotone boundary indices `c : Fin N → ℕ` with
`c 0 = 0`, assigning client `i` the column slice `[c_i, c_{i+1})` (and `[c_{N-1}, F_W)` for the
last client), matching `main.tex:409`. -/
@[expose] def ofBoundaries {F_W N : ℕ} (hN : 0 < N) (c : Fin N → ℕ)
    (hc0 : c ⟨0, hN⟩ = 0) : VerticalPartition F_W N where
  owner j :=
    (Finset.univ.filter fun i : Fin N => c i ≤ j.val).max' <| by
      refine ⟨⟨0, hN⟩, ?_⟩
      simp [hc0]

/-- Exact interval characterization of `VerticalPartition.ofBoundaries`: when `c` is monotone with
`c 0 = 0`, client `i` owns column `j` iff `c i ≤ j` and (when `i + 1 < N`) `j < c (i + 1)`. -/
theorem ofBoundaries_owner_eq_iff {F_W N : ℕ} (hN : 0 < N) (c : Fin N → ℕ)
    (hc0 : c ⟨0, hN⟩ = 0) (hcMono : Monotone c) (i : Fin N) (j : Fin F_W) :
    (ofBoundaries hN c hc0).owner j = i ↔
      c i ≤ j.val ∧ ∀ hi : i.val + 1 < N, j.val < c ⟨i.val + 1, hi⟩ := by
  set S : Finset (Fin N) := Finset.univ.filter fun k : Fin N => c k ≤ j.val
  have hS : S.Nonempty := ⟨⟨0, hN⟩, by simp [S, hc0]⟩
  change S.max' hS = i ↔ _
  constructor
  · intro heq
    have hiS : i ∈ S := heq ▸ Finset.max'_mem S hS
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
    refine ⟨hiS, fun hi => ?_⟩
    by_contra hle
    push Not at hle
    have hmem : (⟨i.val + 1, hi⟩ : Fin N) ∈ S := by
      simp [S, hle]
    have hleMax : (⟨i.val + 1, hi⟩ : Fin N) ≤ S.max' hS := Finset.le_max' S _ hmem
    rw [heq] at hleMax
    exact Nat.not_succ_le_self i.val hleMax
  · rintro ⟨hci, hlt⟩
    have hiS : i ∈ S := by simp [S, hci]
    refine le_antisymm (Finset.max'_le S hS i fun k hk => ?_) (Finset.le_max' S i hiS)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    by_contra hgt
    have hilt : i < k := lt_of_not_ge hgt
    have hi1 : i.val + 1 < N := lt_of_le_of_lt hilt k.isLt
    have hle1 : (⟨i.val + 1, hi1⟩ : Fin N) ≤ k := hilt
    have hmono := hcMono hle1
    have := hlt hi1
    omega

end VerticalPartition

/-- Client `i`'s zero-padded `F_H × F_W` sample matrix: agrees with `X` on client `i`'s columns
(`P.owner j = i`) and is `0` on all other columns (`main.tex:352, 409`). -/
@[expose] def zeroPadSlice {F_H F_W N : ℕ} {R : Type*} [Zero R]
    (P : VerticalPartition F_W N) (X : Matrix (Fin F_H) (Fin F_W) R) (i : Fin N) :
    Matrix (Fin F_H) (Fin F_W) R :=
  Matrix.of fun r j => if P.owner j = i then X r j else 0

/-- **Exact concatenation by summation**: summing all `N` clients' zero-padded matrices recovers
the complete vertically concatenated feature matrix `X` (`main.tex:352, 409`). -/
theorem sum_zeroPadSlice {F_H F_W N : ℕ} {R : Type*} [AddCommMonoid R]
    (P : VerticalPartition F_W N) (X : Matrix (Fin F_H) (Fin F_W) R) :
    ∑ i : Fin N, zeroPadSlice P X i = X := by
  ext r j
  simp only [Matrix.sum_apply, zeroPadSlice, Matrix.of_apply]
  rw [Finset.sum_eq_single (P.owner j)]
  · simp
  · intro i _ hi
    simp [hi.symm]
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

/-- **Client locality of zero-padding**: client `i`'s zero-padded matrix depends solely on its own
columns (`P.owner j = i`), independent of all other clients' features (`main.tex:159, 409`). -/
theorem zeroPadSlice_congr_on_client {F_H F_W N : ℕ} {R : Type*} [Zero R]
    (P : VerticalPartition F_W N) {X Y : Matrix (Fin F_H) (Fin F_W) R} (i : Fin N)
    (hXY : ∀ r j, P.owner j = i → X r j = Y r j) :
    zeroPadSlice P X i = zeroPadSlice P Y i := by
  ext r j
  simp only [zeroPadSlice, Matrix.of_apply]
  split_ifs with h
  · exact hXY r j h
  · rfl

/-! ### V-Pack Additive Packing Maps (`main.tex:350-413`) -/

section VPackMaps

/-- **General `V-Pack` concatenation identity**: for any additive packing map
`pack : Matrix (Fin F_H) (Fin F_W) R →+ V`, summing the packed zero-padded client slices equals
packing the complete vertically partitioned sample `X`. -/
theorem sum_vPack {F_H F_W N : ℕ} {R V : Type*} [AddCommMonoid R] [AddCommMonoid V]
    (P : VerticalPartition F_W N) (pack : Matrix (Fin F_H) (Fin F_W) R →+ V)
    (X : Matrix (Fin F_H) (Fin F_W) R) :
    ∑ i : Fin N, pack (zeroPadSlice P X i) = pack X := by
  rw [← map_sum, sum_zeroPadSlice]

/-- Row-major flattening of an `F_H × F_W` feature matrix into a length-`F_H * F_W` vector. -/
@[expose] def flattenMatrixHom (F_H F_W : ℕ) (R : Type*) [AddCommMonoid R] :
    Matrix (Fin F_H) (Fin F_W) R →+ (Fin (F_H * F_W) → R) where
  toFun X k :=
    let p := finProdFinEquiv.symm k
    X p.1 p.2
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Fully-connected `V-Pack` / POSEIDON alternating packing map: flattens `X`, replicates it `h1`
times with `gap` zeros between replications, and zero-pads to ciphertext slot length `slots`
(`main.tex:352`). -/
@[expose] def fcPackHom (F_H F_W h1 gap slots : ℕ) (R : Type*) [AddCommMonoid R] :
    Matrix (Fin F_H) (Fin F_W) R →+ (Fin slots → R) where
  toFun X k :=
    let stride := F_H * F_W + gap
    if h : 0 < stride ∧ k.val / stride < h1 ∧ k.val % stride < F_H * F_W then
      flattenMatrixHom F_H F_W R X ⟨k.val % stride, h.2.2⟩
    else 0
  map_zero' := by
    funext k
    simp [flattenMatrixHom]
  map_add' X Y := by
    funext k
    dsimp only [Pi.add_apply]
    split_ifs <;> simp [flattenMatrixHom]

/-- Zero-border padding of an `F_H × F_W` matrix by `pad` zeros on all four sides (used before
convolutional sliding-window packing). -/
@[expose] def borderPadHom (F_H F_W pad : ℕ) (R : Type*) [AddCommMonoid R] :
    Matrix (Fin F_H) (Fin F_W) R →+
      Matrix (Fin (F_H + 2 * pad)) (Fin (F_W + 2 * pad)) R where
  toFun X r c :=
    if h : pad ≤ r.val ∧ r.val < pad + F_H ∧ pad ≤ c.val ∧ c.val < pad + F_W then
      X ⟨r.val - pad, by omega⟩ ⟨c.val - pad, by omega⟩
    else 0
  map_zero' := by
    ext r c
    simp
  map_add' X Y := by
    ext r c
    change (if h : pad ≤ r.val ∧ r.val < pad + F_H ∧ pad ≤ c.val ∧ c.val < pad + F_W then
        (X + Y) ⟨r.val - pad, by omega⟩ ⟨c.val - pad, by omega⟩ else 0) =
      (if h : pad ≤ r.val ∧ r.val < pad + F_H ∧ pad ≤ c.val ∧ c.val < pad + F_W then
        X ⟨r.val - pad, by omega⟩ ⟨c.val - pad, by omega⟩ else 0) +
      (if h : pad ≤ r.val ∧ r.val < pad + F_H ∧ pad ≤ c.val ∧ c.val < pad + F_W then
        Y ⟨r.val - pad, by omega⟩ ⟨c.val - pad, by omega⟩ else 0)
    split_ifs <;> simp

/-- Convolutional `V-Pack` / POSEIDON packing map: applies `pad`-border zero padding, extracts all
`f × f` sliding windows at stride `s` in row-major order, flattens each block with optional
inter-block `gap` zeros, and zero-pads to length `slots` (`main.tex:352, 409-410`). -/
@[expose] def convPackHom (F_H F_W pad f s gap slots : ℕ) (R : Type*) [AddCommMonoid R] :
    Matrix (Fin F_H) (Fin F_W) R →+ (Fin slots → R) where
  toFun X k :=
    let H' := F_H + 2 * pad
    let W' := F_W + 2 * pad
    let outH := (H' - f) / s + 1
    let outW := (W' - f) / s + 1
    let bStride := f * f + gap
    if h : 0 < f ∧ 0 < s ∧ f ≤ H' ∧ f ≤ W' ∧ 0 < bStride ∧
        k.val / bStride < outH * outW ∧ k.val % bStride < f * f then
      let b := k.val / bStride
      let o := k.val % bStride
      let bh := b / outW
      let bw := b % outW
      let dh := o / f
      let dw := o % f
      have hbh : bh < outH := (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr (by
        simpa [mul_comm] using h.2.2.2.2.2.1)
      have hbw : bw < outW := Nat.mod_lt b (Nat.succ_pos _)
      have hdh : dh < f := (Nat.div_lt_iff_lt_mul h.1).mpr h.2.2.2.2.2.2
      have hdw : dw < f := Nat.mod_lt o h.1
      have hrow : bh * s + dh < H' := by
        have h1 : bh ≤ (H' - f) / s := Nat.lt_succ_iff.mp hbh
        have h2 : bh * s ≤ H' - f :=
          (Nat.mul_le_mul_right s h1).trans (Nat.div_mul_le_self (H' - f) s)
        omega
      have hcol : bw * s + dw < W' := by
        have h1 : bw ≤ (W' - f) / s := Nat.lt_succ_iff.mp hbw
        have h2 : bw * s ≤ W' - f :=
          (Nat.mul_le_mul_right s h1).trans (Nat.div_mul_le_self (W' - f) s)
        omega
      borderPadHom F_H F_W pad R X ⟨bh * s + dh, hrow⟩ ⟨bw * s + dw, hcol⟩
    else 0
  map_zero' := by
    funext k
    simp [map_zero]
  map_add' X Y := by
    funext k
    dsimp only [Pi.add_apply]
    split_ifs <;> simp [map_add]

/-- Fully-connected `V-Pack` concatenation theorem: summing the clients' FC-packed zero-padded
slices yields the FC-packed complete sample. -/
theorem sum_fcPack {F_H F_W N : ℕ} {R : Type*} [AddCommMonoid R] (h1 gap slots : ℕ)
    (P : VerticalPartition F_W N) (X : Matrix (Fin F_H) (Fin F_W) R) :
    ∑ i : Fin N, fcPackHom F_H F_W h1 gap slots R (zeroPadSlice P X i) =
      fcPackHom F_H F_W h1 gap slots R X :=
  sum_vPack P (fcPackHom F_H F_W h1 gap slots R) X

/-- Convolutional `V-Pack` concatenation theorem: summing the clients' convolution-packed
zero-padded slices yields the convolution-packed complete sample. -/
theorem sum_convPack {F_H F_W N : ℕ} {R : Type*} [AddCommMonoid R] (pad f s gap slots : ℕ)
    (P : VerticalPartition F_W N) (X : Matrix (Fin F_H) (Fin F_W) R) :
    ∑ i : Fin N, convPackHom F_H F_W pad f s gap slots R (zeroPadSlice P X i) =
      convPackHom F_H F_W pad f s gap slots R X :=
  sum_vPack P (convPackHom F_H F_W pad f s gap slots R) X

/-- Lift any additive packing map into coefficient vectors `Fin n → ZMod q` to an additive map into
the ciphertext polynomial ring `CiphertextRing n q`. -/
@[expose] def packToRing {F_H F_W n q : ℕ}
    (pack : Matrix (Fin F_H) (Fin F_W) (ZMod q) →+ (Fin n → ZMod q)) :
    Matrix (Fin F_H) (Fin F_W) (ZMod q) →+ CiphertextRing n q where
  toFun X := Negacyclic.ofCoeffs (pack X)
  map_zero' := by simp [Negacyclic.ext_iff]
  map_add' X Y := by simp [Negacyclic.ext_iff]

end VPackMaps

/-! ### Encrypted Concatenation & End-to-End Secure Vertical Inference (`main.tex:412-418`) -/

section EncryptedInference

variable {n q : ℕ}

/-- **Encrypted Concatenation via Secure Aggregation (`Section IV-B-1`, `main.tex:412`)**:
each client `i` zero-pads its local column subset of `X`, applies the additive packing map `pack`,
and encrypts the result under `cpk`. Summing the resulting ciphertexts at the server yields a
ciphertext whose decryption phase under `csk = ∑ i, sk_i` is `pack X` plus the aggregated
encryption noise. -/
theorem decPhase_encryptedConcatenation {F_H F_W N : ℕ}
    (P : VerticalPartition F_W N)
    (pack : Matrix (Fin F_H) (Fin F_W) (ZMod q) →+ CiphertextRing n q)
    (X : Matrix (Fin F_H) (Fin F_W) (ZMod q))
    (a : CiphertextRing n q) (sks errs r e1 e2 : Fin N → CiphertextRing n q) :
    let cpk := dKeyGen a (fun j => keyGenShare a (sks j) (errs j))
    let cts := fun i => encrypt cpk (r i) (e1 i) (e2 i) (pack (zeroPadSlice P X i))
    decPhase (collectiveSecretKey sks) (evalSum Finset.univ cts) =
      pack X +
        ∑ i : Fin N, ((∑ j : Fin N, errs j) * r i - e1 i * collectiveSecretKey sks + e2 i) := by
  intro cpk cts
  rw [decPhase_secureAggregation, sum_vPack]

/-- **Client-identity permutation invariance (`main.tex:159, 352`)**: summing client ciphertexts at
the server is invariant under any permutation `σ` of client indices, so the server forms the
complete feature ciphertext without knowing clients' identities. -/
theorem encryptedConcatenation_perm_invariant {N : ℕ} (cts : Fin N → Ciphertext n q)
    (σ : Equiv.Perm (Fin N)) :
    evalSum Finset.univ (fun i => cts (σ i)) = evalSum Finset.univ cts :=
  Equiv.sum_comp σ cts

/-- **End-to-End Vertical Secure Inference — Affine / Linear Model (`Section IV-B`,
`main.tex:307-418`)**: composing (1) setup (`dKeyGen`), (2) `V-Pack` and encrypted concatenation
(`evalSum`), (3) encrypted affine inference `W * x + b` with plaintext weight `W` and ciphertext
bias `ctBias` (satisfying `decPhase csk ctBias = b + eBias`), (4) collective public-key switching
(`pubKeySwitchShare`), and (5) coordinator decryption (`aggDecPhase`) recovers
`W * pack X + b` plus the explicit accumulated noise polynomial. -/
theorem endToEnd_vertical_inference_affine {F_H F_W N : ℕ} (hN : 0 < N)
    (P : VerticalPartition F_W N)
    (pack : Matrix (Fin F_H) (Fin F_W) (ZMod q) →+ CiphertextRing n q)
    (X : Matrix (Fin F_H) (Fin F_W) (ZMod q))
    (a : CiphertextRing n q) (sks errs r e1 e2 : Fin N → CiphertextRing n q)
    (W : CiphertextRing n q) (ctBias : Ciphertext n q) (b eBias : CiphertextRing n q)
    (hBias : decPhase (collectiveSecretKey sks) ctBias = b + eBias)
    (aT tsk eT : CiphertextRing n q) (r' e1' e2' : Fin N → CiphertextRing n q) :
    let cpk := dKeyGen a (fun j => keyGenShare a (sks j) (errs j))
    let ctX := evalSum Finset.univ fun i =>
      encrypt cpk (r i) (e1 i) (e2 i) (pack (zeroPadSlice P X i))
    let ctY := evalAdd (evalPlainMul W ctX) ctBias
    let tpk := rlwePublicKey aT tsk eT
    let shares := fun i => pubKeySwitchShare ctY (sks i) tpk (r' i) (e1' i) (e2' i) i
    let encNoise :=
      ∑ i : Fin N, ((∑ j : Fin N, errs j) * r i - e1 i * collectiveSecretKey sks + e2 i)
    let swNoise :=
      eT * (∑ i : Fin N, r' i) - (∑ i : Fin N, e1' i) * tsk + ∑ i : Fin N, e2' i
    aggDecPhase tsk shares =
      (W * pack X + b) + (W * encNoise + eBias + swNoise) := by
  intro cpk ctX ctY tpk shares encNoise swNoise
  rw [aggDecPhase_pubKeySwitch hN]
  have hY : decPhase (collectiveSecretKey sks) ctY = W * (pack X + encNoise) + (b + eBias) := by
    simp only [ctY, decPhase_evalAdd, decPhase_evalPlainMul, hBias]
    rw [decPhase_encryptedConcatenation P pack X a sks errs r e1 e2]
  rw [hY]
  ring

/-- **End-to-End Vertical Secure Inference — Encrypted Neural Layer with Quadratic Activation
(`Section IV-B`, `main.tex:144, 414-418`)**: composing setup, `V-Pack` + encrypted concatenation,
encrypted weight multiplication `evalMul rlk ctW ctX`, polynomial square activation
`evalMul rlk ctLin ctLin` (the CryptoNets/POSEIDON polynomial activation model cited in
`main.tex:144, 416`), collective public-key switching, and coordinator decryption recovers
`(W * pack X)^2` plus the exact accumulated noise polynomial. -/
theorem endToEnd_vertical_inference_quadratic {F_H F_W N : ℕ} (hN : 0 < N)
    (P : VerticalPartition F_W N)
    (pack : Matrix (Fin F_H) (Fin F_W) (ZMod q) →+ CiphertextRing n q)
    (X : Matrix (Fin F_H) (Fin F_W) (ZMod q))
    (a : CiphertextRing n q) (sks errs r e1 e2 : Fin N → CiphertextRing n q)
    (ctW rlk : Ciphertext n q) (W eW eRlk : CiphertextRing n q)
    (hW : decPhase (collectiveSecretKey sks) ctW = W + eW)
    (hRlk : decPhase (collectiveSecretKey sks) rlk =
      collectiveSecretKey sks * collectiveSecretKey sks + eRlk)
    (aT tsk eT : CiphertextRing n q) (r' e1' e2' : Fin N → CiphertextRing n q) :
    let cpk := dKeyGen a (fun j => keyGenShare a (sks j) (errs j))
    let ctX := evalSum Finset.univ fun i =>
      encrypt cpk (r i) (e1 i) (e2 i) (pack (zeroPadSlice P X i))
    let ctLin := evalMul rlk ctW ctX
    let ctY := evalMul rlk ctLin ctLin
    let tpk := rlwePublicKey aT tsk eT
    let shares := fun i => pubKeySwitchShare ctY (sks i) tpk (r' i) (e1' i) (e2' i) i
    let encNoise :=
      ∑ i : Fin N, ((∑ j : Fin N, errs j) * r i - e1 i * collectiveSecretKey sks + e2 i)
    let linErr := W * encNoise + eW * (pack X + encNoise) + ctW.c1 * ctX.c1 * eRlk
    let swNoise :=
      eT * (∑ i : Fin N, r' i) - (∑ i : Fin N, e1' i) * tsk + ∑ i : Fin N, e2' i
    aggDecPhase tsk shares =
      (W * pack X) * (W * pack X) +
        (2 * (W * pack X) * linErr + linErr * linErr + ctLin.c1 * ctLin.c1 * eRlk + swNoise) := by
  intro cpk ctX ctLin ctY tpk shares encNoise linErr swNoise
  rw [aggDecPhase_pubKeySwitch hN]
  have hLin : decPhase (collectiveSecretKey sks) ctLin = W * pack X + linErr := by
    simp only [ctLin, decPhase_evalMul _ _ _ _ _ hRlk, hW]
    rw [decPhase_encryptedConcatenation P pack X a sks errs r e1 e2]
    dsimp only [linErr, encNoise]
    ring
  have hY : decPhase (collectiveSecretKey sks) ctY =
      (W * pack X + linErr) * (W * pack X + linErr) + ctLin.c1 * ctLin.c1 * eRlk := by
    simp only [ctY, decPhase_evalMul _ _ _ _ _ hRlk, hLin]
  rw [hY]
  ring

end EncryptedInference

end Papers.arxiv_2405_03775
