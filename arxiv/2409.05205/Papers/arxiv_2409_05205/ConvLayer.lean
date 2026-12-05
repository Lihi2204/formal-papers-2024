module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang, "Efficient
   Homomorphically Encrypted Convolutional Neural Network Without Rotation", arXiv:2409.05205,
   https://arxiv.org/abs/2409.05205. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05205.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rotation-Free Homomorphic Convolutional Layer Evaluation

This module formalizes the ConvFHE polynomial packing (Section II.C, `main.tex:191-196`),
the proposed shifted filter coefficient packing (`eq:k_batch_new`, `main.tex:255-263`),
Algorithm 1 (`alg:proposed_ext`, `main.tex:209-242`), and the exact extracted-slot complexity count
(`main.tex:410`, Table `tab: HE Conv Cost`) from Sajjad Akherati and Xinmiao Zhang, *Efficient
Homomorphically Encrypted Convolutional Neural Network Without Rotation* (`arXiv:2409.05205`).

## Main definitions

* `convStridedInputPoly`, `convSisoInputPoly`, `convStridedFilterPoly`, `convSisoFilterPoly`:
  single-channel and strided ConvFHE polynomial packings (`main.tex:191`).
* `convBatchInputPoly`, `convBatchFilterPoly`: multi-channel batch packings `i(X)` and
  `f^(n)(X)` (`eq:i_batch`, `eq:k_batch`, `main.tex:193-195`).
* `convProposedFilterPoly`: shifted filter packing `\hat{f}^(n)(X)` (`eq:k_batch_new`,
  `main.tex:255`).
* `convInitServerPoly`, `convServerEvalChannel`, `convClientEvalChannel`, `convExtractSlots`,
  `convNoisePoly`, `convProtocolRun`: the complete server-client joint evaluation protocol of
  Algorithm 1 (`alg:proposed_ext`, `main.tex:209-242`).
* `convValidSlots`: the finite set of extracted output slots `{j + n * (c_i / c_o)}`
  (`main.tex:227-230, 410`).

## Main results

* `coeffs_convBatchInputPoly_mul_filterPoly`, `coeffs_convStridedInputPoly_mul_filterPoly`,
  `coeffs_convSisoInputPoly_mul_filterPoly`: exact correctness of batch, strided, and SISO
  ConvFHE packing (`main.tex:191-196`).
* `convProposedFilterPoly_eq_monomial_mul` and
  `coeffs_convBatchInputPoly_mul_proposedFilterPoly`: shifted filter identity and rotation-free
  recovery of `Δ * Conv(I^(·), F^(·, n))_{k, l}` at slot `c_i * (k * h_i + l) + n * (c_i / c_o)`
  (`main.tex:255-261`).
* `convSlot_injective` and `card_convValidSlots`: zero slot collision across output channels and
  exact count `N * c_o / c_i` of computed coefficients per side (`main.tex:410`, Table I).
* `convProtocolRun_slot` and `convProtocolRun_recovers_batchConv`: end-to-end algebraic
  correctness of Algorithm 1 without ciphertext rotations (`alg:proposed_ext`, `main.tex:209-242`).
-/

public section

namespace Papers.arxiv_2409_05205

open Cslib

/-! ### ConvFHE and Proposed Filter Polynomial Packings -/

section ConvPacking

variable {R : Type*}

/-- Strided single-channel input polynomial
`i^(m),<s>(X) = ∑_{k < w_i, l < h_i} I_{k, l} X^{s * ((k - f_w) * h_i + l)}`
in `R[X] / (X^N + 1)` (`main.tex:191`). -/
def convStridedInputPoly [Ring R] (N s wi hi fw : ℕ) (I : Fin wi → Fin hi → R) :
    Negacyclic R N :=
  ∑ k : Fin wi, ∑ l : Fin hi,
    I k l • negacyclicMonomial N
      ((s : ℤ) * (((k.val : ℤ) - (fw : ℤ)) * (hi : ℤ) + (l.val : ℤ)))

/-- Single-channel ConvFHE input polynomial `i^(m)(X)` (`s = 1`, `main.tex:191`). -/
def convSisoInputPoly [Ring R] (N wi hi fw : ℕ) (I : Fin wi → Fin hi → R) :
    Negacyclic R N :=
  convStridedInputPoly N 1 wi hi fw I

/-- Strided single-channel scaled filter polynomial
`f^(m,n),<s>(X) = ∑_{k < f_w, l < f_h} (Δ * F_{k, l}) X^{s * (h_i * f_w - (k * h_i + l))}`
in `R[X] / (X^N + 1)` (`main.tex:191`). -/
def convStridedFilterPoly [Ring R] (N s hi fw fh : ℕ) (Δ : R) (F : Fin fw → Fin fh → R) :
    Negacyclic R N :=
  ∑ k : Fin fw, ∑ l : Fin fh,
    (Δ * F k l) • negacyclicMonomial N
      ((s : ℤ) * ((hi : ℤ) * (fw : ℤ) - ((k.val : ℤ) * (hi : ℤ) + (l.val : ℤ))))

/-- Single-channel ConvFHE scaled filter polynomial `f^(m,n)(X)` (`s = 1`, `main.tex:191`). -/
def convSisoFilterPoly [Ring R] (N hi fw fh : ℕ) (Δ : R) (F : Fin fw → Fin fh → R) :
    Negacyclic R N :=
  convStridedFilterPoly N 1 hi fw fh Δ F

/-- Multi-channel batch input polynomial
`i(X) = ∑_{0 ≤ m < c_i} i^(m),<s>(X) * X^m` (`eq:i_batch`, `main.tex:193`). -/
def convBatchInputPoly [Ring R] (N s ci wi hi fw : ℕ)
    (I : Fin ci → Fin wi → Fin hi → R) : Negacyclic R N :=
  ∑ m : Fin ci, convStridedInputPoly N s wi hi fw (I m) * negacyclicMonomial N (m.val : ℤ)

/-- Multi-channel ConvFHE filter polynomial for one output channel:
`f^(n)(X) = ∑_{0 ≤ m < c_i} f^(m,n),<s>(X) * X^{-m}` (`eq:k_batch`, `main.tex:194`). -/
def convBatchFilterPoly [Ring R] (N s ci hi fw fh : ℕ) (Δ : R)
    (F : Fin ci → Fin fw → Fin fh → R) : Negacyclic R N :=
  ∑ m : Fin ci, convStridedFilterPoly N s hi fw fh Δ (F m) * negacyclicMonomial N (-(m.val : ℤ))

/-- Proposed rotation-free shifted filter polynomial for output channel `n < c_o`:
`\hat{f}^(n)(X) = ∑_{0 ≤ m < c_i} f^(m,n),<c_i>(X) * X^{n * (c_i / c_o) - m}`
(`eq:k_batch_new`, `main.tex:255`). -/
def convProposedFilterPoly [Ring R] (N ci co hi fw fh : ℕ) (Δ : R)
    (F : Fin ci → Fin fw → Fin fh → R) (n : Fin co) : Negacyclic R N :=
  ∑ m : Fin ci,
    convStridedFilterPoly N ci hi fw fh Δ (F m) *
      negacyclicMonomial N (((n.val * (ci / co) : ℕ) : ℤ) - (m.val : ℤ))

/-- Factorization identity of the proposed shifted filter polynomial (`eq:k_batch_new`,
`main.tex:255`): `\hat{f}^(n)(X) = X^{n * (c_i / c_o)} * f^(n)(X)`. -/
theorem convProposedFilterPoly_eq_monomial_mul [CommRing R] {N ci co hi fw fh : ℕ}
    (hN : N ≠ 0) (Δ : R) (F : Fin ci → Fin fw → Fin fh → R) (n : Fin co) :
    convProposedFilterPoly N ci co hi fw fh Δ F n =
      negacyclicMonomial N ((n.val * (ci / co) : ℕ) : ℤ) *
        convBatchFilterPoly N ci ci hi fw fh Δ F := by
  simp only [convProposedFilterPoly, convBatchFilterPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [sub_eq_add_neg, negacyclicMonomial_add hN]
  ring

private theorem convBatch_exponent_eq_iff {s ci wi hi fw fh : ℕ}
    (hfww : fw ≤ wi) (hfhh : fh ≤ hi) (hci : ci ≤ s)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1))
    (m m' : Fin ci) (k1 : Fin wi) (l1 : Fin hi) (k' : Fin fw) (l' : Fin fh) :
    ((s : ℤ) * (((k1.val : ℤ) - (fw : ℤ)) * (hi : ℤ) + (l1.val : ℤ)) + (m.val : ℤ)) +
        ((s : ℤ) * ((hi : ℤ) * (fw : ℤ) - ((k'.val : ℤ) * (hi : ℤ) + (l'.val : ℤ))) -
          (m'.val : ℤ)) =
        ((s * (k.val * hi + l.val) : ℕ) : ℤ) ↔
      m' = m ∧ k1.val = k.val + k'.val ∧ l1.val = l.val + l'.val := by
  constructor
  · intro heq
    have hsimp :
        (s : ℤ) * (((k1.val : ℤ) - (k'.val : ℤ) - (k.val : ℤ)) * (hi : ℤ) +
          ((l1.val : ℤ) - (l'.val : ℤ) - (l.val : ℤ))) = (m'.val : ℤ) - (m.val : ℤ) := by
      push_cast at heq
      linarith
    set D : ℤ := ((k1.val : ℤ) - (k'.val : ℤ) - (k.val : ℤ)) * (hi : ℤ) +
      ((l1.val : ℤ) - (l'.val : ℤ) - (l.val : ℤ))
    have hD0 : D = 0 := by
      by_contra hD
      rcases lt_or_gt_of_ne hD with hDl | hDg
      · have : (s : ℤ) * D ≤ -(s : ℤ) := by nlinarith
        omega
      · have : (s : ℤ) * D ≥ (s : ℤ) := by nlinarith
        omega
    have hm : m' = m := by
      rw [hD0, mul_zero] at hsimp
      exact Fin.ext (by omega)
    set dk : ℤ := (k1.val : ℤ) - (k'.val : ℤ) - (k.val : ℤ)
    have hdk0 : dk = 0 := by
      by_contra hdk
      rcases lt_or_gt_of_ne hdk with hdkl | hdkg
      · have : dk * (hi : ℤ) ≤ -(hi : ℤ) := by nlinarith
        have : (l1.val : ℤ) - (l'.val : ℤ) - (l.val : ℤ) ≤ (hi : ℤ) - 1 := by omega
        linarith
      · have : dk * (hi : ℤ) ≥ (hi : ℤ) := by nlinarith
        have : (l1.val : ℤ) - (l'.val : ℤ) - (l.val : ℤ) ≥ 1 - (hi : ℤ) := by omega
        linarith
    have hk1 : k1.val = k.val + k'.val := by omega
    have hl1 : l1.val = l.val + l'.val := by
      have hD_exp : dk * (hi : ℤ) + ((l1.val : ℤ) - (l'.val : ℤ) - (l.val : ℤ)) = 0 := hD0
      rw [hdk0, zero_mul, zero_add] at hD_exp
      omega
    exact ⟨hm, hk1, hl1⟩
  · rintro ⟨rfl, hk1, hl1⟩
    push_cast
    have hk1z : (k1.val : ℤ) = (k.val : ℤ) + (k'.val : ℤ) := by exact_mod_cast hk1
    have hl1z : (l1.val : ℤ) = (l.val : ℤ) + (l'.val : ℤ) := by exact_mod_cast hl1
    rw [hk1z, hl1z]
    ring

private theorem convBatch_exponent_bounds {N s ci wi hi fw fh : ℕ}
    (hfww : fw ≤ wi) (hfhh : fh ≤ hi)
    (hci : ci ≤ s) (hs : 1 ≤ s) (hN : wi * hi * s ≤ N)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1))
    (m m' : Fin ci) (k1 : Fin wi) (l1 : Fin hi) (k' : Fin fw) (l' : Fin fh) :
    ((s * (k.val * hi + l.val) : ℕ) : ℤ) - (N : ℤ) <
      ((s : ℤ) * (((k1.val : ℤ) - (fw : ℤ)) * (hi : ℤ) + (l1.val : ℤ)) + (m.val : ℤ)) +
        ((s : ℤ) * ((hi : ℤ) * (fw : ℤ) - ((k'.val : ℤ) * (hi : ℤ) + (l'.val : ℤ))) -
          (m'.val : ℤ)) ∧
    ((s : ℤ) * (((k1.val : ℤ) - (fw : ℤ)) * (hi : ℤ) + (l1.val : ℤ)) + (m.val : ℤ)) +
        ((s : ℤ) * ((hi : ℤ) * (fw : ℤ) - ((k'.val : ℤ) * (hi : ℤ) + (l'.val : ℤ))) -
          (m'.val : ℤ)) <
      ((s * (k.val * hi + l.val) : ℕ) : ℤ) + (N : ℤ) := by
  have hNz : (wi : ℤ) * (hi : ℤ) * (s : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hsz : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs
  have hkz : (k.val : ℤ) ≤ (wi : ℤ) - (fw : ℤ) := by omega
  have hlz : (l.val : ℤ) ≤ (hi : ℤ) - (fh : ℤ) := by omega
  have hk1_ub : (k1.val : ℤ) ≤ (wi : ℤ) - 1 := by omega
  have hl1_ub : (l1.val : ℤ) ≤ (hi : ℤ) - 1 := by omega
  have hk'_ub : (k'.val : ℤ) ≤ (fw : ℤ) - 1 := by omega
  have hl'_ub : (l'.val : ℤ) ≤ (fh : ℤ) - 1 := by omega
  have hm_ub : (m.val : ℤ) ≤ (s : ℤ) - 1 := by omega
  have hm'_ub : (m'.val : ℤ) ≤ (s : ℤ) - 1 := by omega
  have hhi_pos : (0 : ℤ) ≤ (hi : ℤ) := by omega
  constructor
  · have h1 : (k.val : ℤ) * (hi : ℤ) + (l.val : ℤ) - (wi : ℤ) * (hi : ℤ) ≤
        -((fw : ℤ) - 1) * (hi : ℤ) - (fh : ℤ) := by nlinarith [hkz, hlz, hhi_pos]
    have h2 : ((k1.val : ℤ) - (k'.val : ℤ)) * (hi : ℤ) + ((l1.val : ℤ) - (l'.val : ℤ)) ≥
        -((fw : ℤ) - 1) * (hi : ℤ) - ((fh : ℤ) - 1) := by nlinarith [hk'_ub, hl'_ub, hhi_pos]
    have h3 : (s : ℤ) * ((k.val : ℤ) * (hi : ℤ) + (l.val : ℤ)) - (N : ℤ) ≤
        (s : ℤ) * (-((fw : ℤ) - 1) * (hi : ℤ) - (fh : ℤ)) := by nlinarith [h1, hNz, hsz]
    have h4 : (s : ℤ) * (((k1.val : ℤ) - (k'.val : ℤ)) * (hi : ℤ) +
        ((l1.val : ℤ) - (l'.val : ℤ))) + ((m.val : ℤ) - (m'.val : ℤ)) ≥
        (s : ℤ) * (-((fw : ℤ) - 1) * (hi : ℤ) - (fh : ℤ)) + 1 := by nlinarith [h2, hm'_ub, hsz]
    push_cast
    linarith [h3, h4]
  · have h1 : ((k1.val : ℤ) - (k'.val : ℤ)) * (hi : ℤ) + ((l1.val : ℤ) - (l'.val : ℤ)) ≤
        (wi : ℤ) * (hi : ℤ) - 1 := by nlinarith [hk1_ub, hl1_ub, hhi_pos]
    have h2 : (s : ℤ) * (((k1.val : ℤ) - (k'.val : ℤ)) * (hi : ℤ) +
        ((l1.val : ℤ) - (l'.val : ℤ))) + ((m.val : ℤ) - (m'.val : ℤ)) ≤
        (s : ℤ) * ((wi : ℤ) * (hi : ℤ)) - 1 := by nlinarith [h1, hm_ub, hsz]
    have h3 : (0 : ℤ) ≤ (s : ℤ) * ((k.val : ℤ) * (hi : ℤ) + (l.val : ℤ)) := by positivity
    push_cast
    linarith [h2, h3, hNz]

/-- Slot index bound `s * (k * h_i + l) < N` for valid convolution output coordinates
`(k, l)` whenever `w_i * h_i * s ≤ N`. -/
theorem convBatchSlot_lt {N s wi hi fw fh : ℕ}
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hs : 1 ≤ s) (hN : wi * hi * s ≤ N)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) :
    s * (k.val * hi + l.val) < N := by
  have h1 : k.val + 1 ≤ wi := by omega
  have h2 : l.val < hi := by omega
  have h3 : k.val * hi + l.val < wi * hi := by nlinarith
  nlinarith

/-- **Batch ConvFHE Packing Correctness (`main.tex:196`)**: for `s ≥ c_i` and `N ≥ w_i * h_i * s`,
the `s * (k * h_i + l)`-th coefficient of `i(X) * f^(n)(X)` in `R[X] / (X^N + 1)` equals
`Δ * Conv(I^(·), F^(·, n))_{k, l}`. -/
theorem coeffs_convBatchInputPoly_mul_filterPoly [CommRing R] {N s ci wi hi fw fh : ℕ}
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hci : ci ≤ s) (hs : 1 ≤ s) (hN : wi * hi * s ≤ N)
    (Δ : R) (I : Fin ci → Fin wi → Fin hi → R) (F : Fin ci → Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) :
    (convBatchInputPoly N s ci wi hi fw I * convBatchFilterPoly N s ci hi fw fh Δ F).coeffs
        ⟨s * (k.val * hi + l.val), convBatchSlot_lt hfw hfww hfh hfhh hs hN k l⟩ =
      Δ * batchConv I F k l hfww hfhh := by
  have hslot_lt := convBatchSlot_lt hfw hfww hfh hfhh hs hN k l
  have hNne : N ≠ 0 := by omega
  have hexpand :
      convBatchInputPoly N s ci wi hi fw I * convBatchFilterPoly N s ci hi fw fh Δ F =
      ∑ m : Fin ci, ∑ m' : Fin ci, ∑ k' : Fin fw, ∑ l' : Fin fh,
        ∑ k1 : Fin wi, ∑ l1 : Fin hi,
          (I m k1 l1 * (Δ * F m' k' l')) •
            negacyclicMonomial N
              (((s : ℤ) * (((k1.val : ℤ) - (fw : ℤ)) * (hi : ℤ) + (l1.val : ℤ)) + (m.val : ℤ)) +
                ((s : ℤ) * ((hi : ℤ) * (fw : ℤ) - ((k'.val : ℤ) * (hi : ℤ) + (l'.val : ℤ))) -
                  (m'.val : ℤ))) := by
    rw [convBatchInputPoly, convBatchFilterPoly, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m' _ ↦ ?_
    rw [convStridedFilterPoly, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [convStridedInputPoly, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k1 _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l1 _ ↦ ?_
    rw [smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← negacyclicMonomial_add hNne, ← negacyclicMonomial_add hNne,
      ← negacyclicMonomial_add hNne]
    congr 2
  rw [hexpand]
  simp only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul]
  have hterms : ∀ (m m' : Fin ci) (k' : Fin fw) (l' : Fin fh) (k1 : Fin wi) (l1 : Fin hi),
      I m k1 l1 * (Δ * F m' k' l') *
        (negacyclicMonomial (R := R) N
          (((s : ℤ) * (((k1.val : ℤ) - (fw : ℤ)) * (hi : ℤ) + (l1.val : ℤ)) + (m.val : ℤ)) +
            ((s : ℤ) * ((hi : ℤ) * (fw : ℤ) - ((k'.val : ℤ) * (hi : ℤ) + (l'.val : ℤ))) -
              (m'.val : ℤ)))).coeffs ⟨s * (k.val * hi + l.val), hslot_lt⟩ =
        if m' = m ∧ k1.val = k.val + k'.val ∧ l1.val = l.val + l'.val then
          I m k1 l1 * (Δ * F m' k' l')
        else 0 := by
    intro m m' k' l' k1 l1
    obtain ⟨hlo, hhi⟩ :=
      convBatch_exponent_bounds hfww hfhh hci hs hN k l m m' k1 l1 k' l'
    rw [coeffs_negacyclicMonomial_of_bounds hslot_lt hlo hhi]
    simp only [convBatch_exponent_eq_iff hfww hfhh hci k l m m' k1 l1 k' l']
    split_ifs <;> simp
  simp_rw [hterms]
  rw [batchConv_eq_sum_sisoConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_eq_single m]
  · rw [sisoConv_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l' _ ↦ ?_
    rw [Finset.sum_eq_single (⟨k.val + k'.val, by omega⟩ : Fin wi)]
    · rw [Finset.sum_eq_single (⟨l.val + l'.val, by omega⟩ : Fin hi)]
      · simp only [true_and, ↓reduceIte]
        ring
      · intro l1 _ hl1
        have hl1ne : l1.val ≠ l.val + l'.val := fun h ↦ hl1 (Fin.ext h)
        simp [hl1ne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · intro k1 _ hk1
      refine Finset.sum_eq_zero fun l1 _ ↦ ?_
      have hk1ne : k1.val ≠ k.val + k'.val := fun h ↦ hk1 (Fin.ext h)
      simp [hk1ne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro m' _ hm'
    refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun l' _ ↦
      Finset.sum_eq_zero fun k1 _ ↦ Finset.sum_eq_zero fun l1 _ ↦ ?_
    simp [hm']
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Strided Single-Channel ConvFHE Correctness (`main.tex:191`)**: for `s ≥ 1` and
`N ≥ w_i * h_i * s`, the `s * (k * h_i + l)`-th coefficient of
`i^(m),<s>(X) * f^(m,n),<s>(X)` equals `Δ * Conv(I, F)_{k, l}`. -/
theorem coeffs_convStridedInputPoly_mul_filterPoly [CommRing R] {N s wi hi fw fh : ℕ}
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hs : 1 ≤ s) (hN : wi * hi * s ≤ N)
    (Δ : R) (I : Fin wi → Fin hi → R) (F : Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) :
    (convStridedInputPoly N s wi hi fw I * convStridedFilterPoly N s hi fw fh Δ F).coeffs
        ⟨s * (k.val * hi + l.val), convBatchSlot_lt hfw hfww hfh hfhh hs hN k l⟩ =
      Δ * sisoConv I F k l hfww hfhh := by
  have h := coeffs_convBatchInputPoly_mul_filterPoly (ci := 1) hfw hfww hfh hfhh hs hs hN
    Δ (fun _ ↦ I) (fun _ ↦ F) k l
  simpa [convBatchInputPoly, convBatchFilterPoly, batchConv_eq_sum_sisoConv] using h

/-- **Single-Channel ConvFHE Correctness (`main.tex:191`)**: for `N ≥ w_i * h_i`, the
`(k * h_i + l)`-th coefficient of `i^(m)(X) * f^(m,n)(X)` equals `Δ * Conv(I, F)_{k, l}`. -/
theorem coeffs_convSisoInputPoly_mul_filterPoly [CommRing R] {N wi hi fw fh : ℕ}
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hN : wi * hi ≤ N)
    (Δ : R) (I : Fin wi → Fin hi → R) (F : Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) :
    (convSisoInputPoly N wi hi fw I * convSisoFilterPoly N hi fw fh Δ F).coeffs
        ⟨k.val * hi + l.val, by
          have := convBatchSlot_lt hfw hfww hfh hfhh le_rfl (by omega : wi * hi * 1 ≤ N) k l
          simpa using this⟩ =
      Δ * sisoConv I F k l hfww hfhh := by
  have h := coeffs_convStridedInputPoly_mul_filterPoly (s := 1) hfw hfww hfh hfhh le_rfl
    (by omega : wi * hi * 1 ≤ N) Δ I F k l
  simpa [convSisoInputPoly, convSisoFilterPoly] using h

/-- Output slot index bound `c_i * (k * h_i + l) + n * (c_i / c_o) < N` for the proposed
rotation-free Conv packing (`main.tex:255-261`). -/
theorem convProposedSlot_lt {N ci co wi hi fw fh : ℕ}
    (hci : 0 < ci) (hco : 0 < co) (hdvd : co ∣ ci)
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hN : wi * hi * ci ≤ N)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) (n : Fin co) :
    ci * (k.val * hi + l.val) + n.val * (ci / co) < N := by
  have hq : co * (ci / co) = ci := Nat.mul_div_cancel' hdvd
  have hstep_pos : 0 < ci / co := Nat.div_pos (Nat.le_of_dvd hci hdvd) hco
  have hn_lt : n.val * (ci / co) < ci := by
    have : (n.val + 1) * (ci / co) ≤ co * (ci / co) := Nat.mul_le_mul_right _ n.isLt
    nlinarith
  have hk_lt : k.val * hi + l.val + 1 ≤ wi * hi := by
    have h1 : k.val + 1 ≤ wi := by omega
    have h2 : l.val < hi := by omega
    nlinarith
  nlinarith

/-- **Proposed Rotation-Free Conv Packing Correctness (`main.tex:255-261`)**:
assuming `c_o ∣ c_i` and `N ≥ w_i * h_i * c_i`, the coefficient of
`X^{c_i * (k * h_i + l) + n * (c_i / c_o)}` in `i(X) * \hat{f}^(n)(X)` equals
`Δ * Conv(I^(·), F^(·, n))_{k, l}` without any ciphertext rotation. -/
theorem coeffs_convBatchInputPoly_mul_proposedFilterPoly [CommRing R] {N ci co wi hi fw fh : ℕ}
    (hci : 0 < ci) (hco : 0 < co) (hdvd : co ∣ ci)
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hN : wi * hi * ci ≤ N)
    (Δ : R) (I : Fin ci → Fin wi → Fin hi → R) (F : Fin ci → Fin fw → Fin fh → R)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) (n : Fin co) :
    (convBatchInputPoly N ci ci wi hi fw I *
        convProposedFilterPoly N ci co hi fw fh Δ F n).coeffs
        ⟨ci * (k.val * hi + l.val) + n.val * (ci / co),
          convProposedSlot_lt hci hco hdvd hfw hfww hfh hfhh hN k l n⟩ =
      Δ * batchConv I F k l hfww hfhh := by
  have hslot := convProposedSlot_lt hci hco hdvd hfw hfww hfh hfhh hN k l n
  have hNne : N ≠ 0 := by omega
  rw [convProposedFilterPoly_eq_monomial_mul hNne, mul_left_comm,
    coeffs_negacyclicMonomial_mul_of_add_lt hslot]
  exact coeffs_convBatchInputPoly_mul_filterPoly hfw hfww hfh hfhh le_rfl hci hN Δ I F k l

end ConvPacking

/-! ### Slot Disjointness, Complexity Count, and Algorithm 1 (`alg:proposed_ext`) -/

section ConvProtocol

variable {R : Type*}

/-- Slot index `t * c_i + n * (c_i / c_o)` stays within `Fin N` when `c_o ∣ c_i` and
`c_i ∣ N`. -/
theorem convSlot_lt {N ci co : ℕ} (hci : 0 < ci) (hco : 0 < co)
    (hdvd_c : co ∣ ci) (hdvd_N : ci ∣ N)
    (t : Fin (N / ci)) (n : Fin co) :
    t.val * ci + n.val * (ci / co) < N := by
  have hq : co * (ci / co) = ci := Nat.mul_div_cancel' hdvd_c
  have hN : N / ci * ci = N := Nat.div_mul_cancel hdvd_N
  have hstep_pos : 0 < ci / co := Nat.div_pos (Nat.le_of_dvd hci hdvd_c) hco
  have hn_lt : n.val * (ci / co) < ci := by
    have : (n.val + 1) * (ci / co) ≤ co * (ci / co) := Nat.mul_le_mul_right _ n.isLt
    nlinarith
  have ht_le : (t.val + 1) * ci ≤ N / ci * ci := Nat.mul_le_mul_right _ t.isLt
  nlinarith

/-- Distinct pairs `(t, n)` map to pairwise distinct slots `t * c_i + n * (c_i / c_o)`
(zero slot collisions across output channels, `main.tex:227-230, 261`). -/
theorem convSlot_injective {ci co : ℕ} (hci : 0 < ci) (hco : 0 < co) (hdvd : co ∣ ci) :
    Function.Injective fun p : ℕ × Fin co ↦ p.1 * ci + p.2.val * (ci / co) := by
  rintro ⟨t₁, n₁⟩ ⟨t₂, n₂⟩ h
  have hq : co * (ci / co) = ci := Nat.mul_div_cancel' hdvd
  have hstep_pos : 0 < ci / co := Nat.div_pos (Nat.le_of_dvd hci hdvd) hco
  have hn₁ : n₁.val * (ci / co) < ci := by
    have : (n₁.val + 1) * (ci / co) ≤ co * (ci / co) := Nat.mul_le_mul_right _ n₁.isLt
    nlinarith
  have hn₂ : n₂.val * (ci / co) < ci := by
    have : (n₂.val + 1) * (ci / co) ≤ co * (ci / co) := Nat.mul_le_mul_right _ n₂.isLt
    nlinarith
  have ht : t₁ = t₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  subst ht
  have hnval : n₁.val = n₂.val := by nlinarith
  exact Prod.ext rfl (Fin.ext hnval)

/-- The finite set of all valid extracted output slots `{t * c_i + n * (c_i / c_o)}`
across `0 ≤ t < N / c_i` and `0 ≤ n < c_o` (`main.tex:227-230, 410`). -/
def convValidSlots {N ci co : ℕ} (hci : 0 < ci) (hco : 0 < co)
    (hdvd_c : co ∣ ci) (hdvd_N : ci ∣ N) : Finset (Fin N) :=
  Finset.univ.image fun p : Fin (N / ci) × Fin co ↦
    ⟨p.1.val * ci + p.2.val * (ci / co), convSlot_lt hci hco hdvd_c hdvd_N p.1 p.2⟩

/-- **Conv Layer Extracted Coefficient Count (`main.tex:410`, Table `tab: HE Conv Cost`)**:
assuming `c_o ∣ c_i` and `c_i ∣ N`, the exact number of coefficients that must be computed from
polynomial multiplications on each side (server and client) is `N * c_o / c_i`. -/
theorem card_convValidSlots {N ci co : ℕ} (hci : 0 < ci) (hco : 0 < co)
    (hdvd_c : co ∣ ci) (hdvd_N : ci ∣ N) :
    (convValidSlots hci hco hdvd_c hdvd_N).card = N * co / ci := by
  rw [convValidSlots, Finset.card_image_of_injective]
  · simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    exact Nat.div_mul_right_comm hdvd_N co
  · rintro ⟨t₁, n₁⟩ ⟨t₂, n₂⟩ h
    have hval : t₁.val * ci + n₁.val * (ci / co) = t₂.val * ci + n₂.val * (ci / co) :=
      congrArg Fin.val h
    have heq := convSlot_injective hci hco hdvd_c (a₁ := (t₁.val, n₁)) (a₂ := (t₂.val, n₂)) hval
    exact Prod.ext (Fin.ext (congrArg (fun p : ℕ × Fin co ↦ p.1) heq))
      (congrArg (fun p : ℕ × Fin co ↦ p.2) heq)

/-- Server initialization polynomial `p^(n)(X) = \hat{f}^(n)(X) * a(X) + e_Δ^(n)(X)`
(Algorithm 1, Line 3, `main.tex:217`). -/
def convInitServerPoly [CommRing R] {N : ℕ} (a fhat eDelta : Negacyclic R N) :
    Negacyclic R N :=
  fhat * a + eDelta

/-- Explicit formula for `convInitServerPoly`. -/
theorem convInitServerPoly_eq [CommRing R] {N : ℕ} (a fhat eDelta : Negacyclic R N) :
    convInitServerPoly a fhat eDelta = fhat * a + eDelta := by
  simp [convInitServerPoly]

/-- Server evaluation step `c_0^(n)(X) = c_0(X) * \hat{f}^(n)(X)`
(Algorithm 1, Line 11, `main.tex:226`). -/
def convServerEvalChannel [CommRing R] {N : ℕ} (c0 fhat : Negacyclic R N) :
    Negacyclic R N :=
  c0 * fhat

/-- Client evaluation and decryption step `c_1^(n)(X) = v(X) * s(X) * p^(n)(X)`
(Algorithm 1, Line 18, `main.tex:234`). -/
def convClientEvalChannel [CommRing R] {N : ℕ} (v s p : Negacyclic R N) :
    Negacyclic R N :=
  v * s * p

/-- Channel-combining slot extraction (Algorithm 1, Lines 12–14 and 19–21, `main.tex:227-237`):
places slot `j + n * (c_i / c_o)` from channel `n` into slot `j + n * (c_i / c_o)` of the
combined polynomial and sets all remaining invalid slots to `0`. -/
def convExtractSlots [Zero R] (N ci co : ℕ) (ch : Fin co → Negacyclic R N) :
    Negacyclic R N :=
  Negacyclic.ofCoeffs fun idx : Fin N ↦
    if 0 < ci ∧ 0 < co ∧ co ∣ ci ∧ (ci / co) ∣ (idx.val % ci) then
      let n : ℕ := (idx.val % ci) / (ci / co)
      if hn : n < co then (ch ⟨n, hn⟩).coeffs idx else 0
    else 0

/-- Slot extraction is additive across channel families. -/
theorem convExtractSlots_add [AddCommGroup R] (N ci co : ℕ)
    (f g : Fin co → Negacyclic R N) :
    convExtractSlots N ci co (fun n ↦ f n + g n) =
      convExtractSlots N ci co f + convExtractSlots N ci co g := by
  ext idx
  simp only [convExtractSlots, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_add, Pi.add_apply]
  split_ifs <;> simp

/-- Extracting at any valid slot `t * c_i + n * (c_i / c_o) < N` recovers the exact coefficient
of channel `n` at that slot (`main.tex:229, 237`). -/
theorem coeffs_convExtractSlots_slot [Zero R] {N ci co t : ℕ}
    (hci : 0 < ci) (hco : 0 < co) (hdvd : co ∣ ci)
    (ch : Fin co → Negacyclic R N) (n : Fin co)
    (hlt : t * ci + n.val * (ci / co) < N) :
    (convExtractSlots N ci co ch).coeffs ⟨t * ci + n.val * (ci / co), hlt⟩ =
      (ch n).coeffs ⟨t * ci + n.val * (ci / co), hlt⟩ := by
  have hq : co * (ci / co) = ci := Nat.mul_div_cancel' hdvd
  have hstep_pos : 0 < ci / co := Nat.div_pos (Nat.le_of_dvd hci hdvd) hco
  have hn_lt : n.val * (ci / co) < ci := by
    have : (n.val + 1) * (ci / co) ≤ co * (ci / co) := Nat.mul_le_mul_right _ n.isLt
    nlinarith
  have hmod : (t * ci + n.val * (ci / co)) % ci = n.val * (ci / co) := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hn_lt]
  have hdvd_rem : (ci / co) ∣ (t * ci + n.val * (ci / co)) % ci := by
    rw [hmod]
    exact dvd_mul_left (ci / co) n.val
  have hdiv : ((t * ci + n.val * (ci / co)) % ci) / (ci / co) = n.val := by
    rw [hmod, Nat.mul_div_cancel _ hstep_pos]
  simp only [convExtractSlots, Negacyclic.coeffs_ofCoeffs, hci, hco, hdvd, hdvd_rem, and_self,
    ↓reduceIte, hdiv, n.isLt, ↓reduceDIte, Fin.eta]

/-- Effective noise polynomial for channel `n` in Algorithm 1:
`v * e * \hat{f}^(n) + e_0 * \hat{f}^(n) + v * s * e_Δ^(n)`. -/
def convNoisePoly [CommRing R] {N : ℕ} (e v e0 s fhat eDelta : Negacyclic R N) :
    Negacyclic R N :=
  v * e * fhat + e0 * fhat + v * s * eDelta

/-- Full server-client execution of Algorithm 1 (`alg:proposed_ext`, `main.tex:209-242`):
client computes `c_0`, server evaluates `c_0^(n)` and extracts `c_0^r`, client evaluates
`c_1^(n) = v * s * p^(n)` and extracts `c_1^r`, and client outputs `r = c_0^r + c_1^r`. -/
def convProtocolRun [CommRing R] (N ci co : ℕ)
    (pk : CkksPublicKey R N) (s v e0 m : Negacyclic R N)
    (fhat eDelta : Fin co → Negacyclic R N) : Negacyclic R N :=
  let c0 := ckksEncryptC0 pk v e0 m
  let c0r := convExtractSlots N ci co fun n ↦ convServerEvalChannel c0 (fhat n)
  let c1r := convExtractSlots N ci co fun n ↦
    convClientEvalChannel v s (convInitServerPoly pk.a (fhat n) (eDelta n))
  c0r + c1r

/-- Shifted server product identity (`main.tex:259`):
`c_0 * \hat{f}^(n) = X^{n * (c_i / c_o)} * (c_0 * f^(n))`. -/
theorem convServerEvalChannel_proposed_eq [CommRing R] {N ci co hi fw fh : ℕ}
    (hN : N ≠ 0) (c0 : Negacyclic R N) (Δ : R)
    (F : Fin ci → Fin fw → Fin fh → R) (n : Fin co) :
    convServerEvalChannel c0 (convProposedFilterPoly N ci co hi fw fh Δ F n) =
      negacyclicMonomial N ((n.val * (ci / co) : ℕ) : ℤ) *
        (c0 * convBatchFilterPoly N ci ci hi fw fh Δ F) := by
  simp only [convServerEvalChannel]
  rw [convProposedFilterPoly_eq_monomial_mul hN]
  ring

/-- **Algorithm 1 Slotwise Decryption Identity (`alg:proposed_ext`, `main.tex:209-242`)**:
at every valid slot `t * c_i + n * (c_i / c_o) < N`, the combined output `r = c_0^r + c_1^r`
equals `(m * \hat{f}^(n)) + convNoisePoly` at that slot, with zero ciphertext rotations. -/
theorem convProtocolRun_slot [CommRing R] {N ci co t : ℕ}
    (hci : 0 < ci) (hco : 0 < co) (hdvd : co ∣ ci)
    (s a e v e0 m : Negacyclic R N)
    (fhat eDelta : Fin co → Negacyclic R N)
    (n : Fin co) (hlt : t * ci + n.val * (ci / co) < N) :
    (convProtocolRun N ci co (ckksKeyGen s a e) s v e0 m fhat eDelta).coeffs
        ⟨t * ci + n.val * (ci / co), hlt⟩ =
      (m * fhat n).coeffs ⟨t * ci + n.val * (ci / co), hlt⟩ +
        (convNoisePoly e v e0 s (fhat n) (eDelta n)).coeffs
          ⟨t * ci + n.val * (ci / co), hlt⟩ := by
  simp only [convProtocolRun, Negacyclic.coeffs_add, Pi.add_apply]
  rw [coeffs_convExtractSlots_slot hci hco hdvd _ n hlt,
    coeffs_convExtractSlots_slot hci hco hdvd _ n hlt]
  simp only [convServerEvalChannel, convClientEvalChannel, convInitServerPoly,
    ckksKeyGen_a, convNoisePoly]
  rw [← Pi.add_apply, ← Negacyclic.coeffs_add, ckksSplitDecrypt_eq,
    Negacyclic.coeffs_add, Pi.add_apply]

/-- **End-to-End Correctness of Algorithm 1 (`alg:proposed_ext`, `main.tex:209-242, 255-263`)**:
with batch-packed input `m = Δ_in • i(X)` and proposed shifted filters `\hat{f}^(n)(X)`, every
output channel `n < c_o` and valid spatial coordinate `(k, l)` is recovered directly at slot
`c_i * (k * h_i + l) + n * (c_i / c_o)` of `r(X) = c_0^r(X) + c_1^r(X)` as
`Δ_in * Δ * Conv(I^(·), F^(·, n))_{k, l} + noise`, without any ciphertext rotation. -/
theorem convProtocolRun_recovers_batchConv [CommRing R] {N ci co wi hi fw fh : ℕ}
    (hci : 0 < ci) (hco : 0 < co) (hdvd : co ∣ ci)
    (hfw : 1 ≤ fw) (hfww : fw ≤ wi) (hfh : 1 ≤ fh) (hfhh : fh ≤ hi)
    (hN : wi * hi * ci ≤ N)
    (s a e v e0 : Negacyclic R N) (Δ_in Δ : R)
    (I : Fin ci → Fin wi → Fin hi → R)
    (F : Fin co → Fin ci → Fin fw → Fin fh → R)
    (eDelta : Fin co → Negacyclic R N)
    (k : Fin (wi - fw + 1)) (l : Fin (hi - fh + 1)) (n : Fin co) :
    (convProtocolRun N ci co (ckksKeyGen s a e) s v e0
        (Δ_in • convBatchInputPoly N ci ci wi hi fw I)
        (fun n' ↦ convProposedFilterPoly N ci co hi fw fh Δ (F n') n')
        eDelta).coeffs
        ⟨ci * (k.val * hi + l.val) + n.val * (ci / co),
          convProposedSlot_lt hci hco hdvd hfw hfww hfh hfhh hN k l n⟩ =
      Δ_in * Δ * batchConv I (F n) k l hfww hfhh +
        (convNoisePoly e v e0 s
          (convProposedFilterPoly N ci co hi fw fh Δ (F n) n) (eDelta n)).coeffs
          ⟨ci * (k.val * hi + l.val) + n.val * (ci / co),
            convProposedSlot_lt hci hco hdvd hfw hfww hfh hfhh hN k l n⟩ := by
  have hslot := convProposedSlot_lt hci hco hdvd hfw hfww hfh hfhh hN k l n
  have hslot' : (k.val * hi + l.val) * ci + n.val * (ci / co) < N := by
    simpa [Nat.mul_comm] using hslot
  have hstep := convProtocolRun_slot (t := k.val * hi + l.val) hci hco hdvd s a e v e0
    (Δ_in • convBatchInputPoly N ci ci wi hi fw I)
    (fun n' ↦ convProposedFilterPoly N ci co hi fw fh Δ (F n') n') eDelta n hslot'
  have hidx : (⟨ci * (k.val * hi + l.val) + n.val * (ci / co), hslot⟩ : Fin N) =
      ⟨(k.val * hi + l.val) * ci + n.val * (ci / co), hslot'⟩ := by
    ext
    dsimp
    ring
  rw [hidx, hstep, smul_mul_assoc, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
    ← hidx, coeffs_convBatchInputPoly_mul_proposedFilterPoly hci hco hdvd hfw hfww hfh hfhh
      hN Δ I (F n) k l n, ← mul_assoc]

end ConvProtocol

end Papers.arxiv_2409_05205
