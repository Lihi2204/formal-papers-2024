module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Lin, Yasir Glani, Ping Luo, "Low-Latency
   Privacy-Preserving Deep Learning Design via Secure MPC", arXiv:2407.18982,
   https://arxiv.org/abs/2407.18982. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.MPC.Beaver
public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions, Background MPC Primitives, and Multivariate Beaver Algebra (`arXiv:2407.18982`)

This module formalizes the background primitives from Section 2 and the algebraic carriers and
expansion identities of multivariate Beaver multiplication from Section 4.1 of Ke Lin, Yasir Glani,
and Ping Luo, *"Low-Latency Privacy-Preserving Deep Learning Design via Secure MPC"*
(`arXiv:2407.18982`).

## Main definitions

* `Papers.arxiv_2407_18982.fixedPointScale`, `fixedPointEncode`, `fixedPointDecode`:
  Section 2.1 fixed-point encoding `x = ⌊2^L x_F⌉` and decoding `x_F ≈ x / 2^L`.
* `Papers.arxiv_2407_18982.additiveUniformScheme`:
  1:1 recall of `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme` for
  additive secret sharing over a finite ring `ZMod Q`.
* `Papers.arxiv_2407_18982.BeaverTripleShare`, `beaverMulProtocol`:
  1:1 recalls of `Cslib.Crypto.Protocols.MPC.Beaver.TripleShare` and `beaverMulProtocol` for
  Algorithm 1.
* `Papers.arxiv_2407_18982.HigherSubset`, `NonemptySubset`, `MultivariateShare`:
  one party's preshared auxiliary sets `{𝒜_1, ..., 𝒜_n}` for `n`-ary multivariate Beaver
  multiplication (Section 4.1).
* `Papers.arxiv_2407_18982.localMaskedDiff`, `multivariateMulShare`, `multivariateBaseTerm`:
  per-party local masked difference `[δ_i]_p = [x_i]_p - [a_i]_p` and local output share formula
  from Equation (2) and Algorithm 2.

## Main results

* `Papers.arxiv_2407_18982.fixedPointEncode_decode_error_le`:
  rounding accuracy `|fixedPointDecode L (fixedPointEncode L xF) - xF| ≤ 1 / (2 * 2^L)`.
* `Papers.arxiv_2407_18982.additiveShareSum_add`, `additiveShareSum_smul`:
  additive homomorphism of secret shares (Section 2.2).
* `Papers.arxiv_2407_18982.beaverMul_correct`, `beaverMul_private`:
  correctness and proper-coalition semi-honest privacy of Algorithm 1, recalled directly from
  `CslibFrontier.Crypto.Protocols.MPC.Beaver`.
* `Papers.arxiv_2407_18982.prod_eq_sum_subsets`:
  Equation (1), expanding `∏ x_i = ∏ (δ_i + a_i)` over subsets.
* `Papers.arxiv_2407_18982.sum_multivariateMulShare_eq_prod`:
  Equation (2), exact algebraic reconstruction of the `n`-ary product
  from local shares over any commutative ring `R`.
* `Papers.arxiv_2407_18982.multivariateMulShare_two_eq_beaverMulShare`:
  exact specialization of `multivariateMulShare` at `n = 2` to
  `Cslib.Crypto.Protocols.MPC.Beaver.beaverMulShare`.
* `Papers.arxiv_2407_18982.card_nonemptySubset`, `card_higherSubset`:
  exact cardinality `2^n - 1` of the preshared auxiliary sets `{𝒜_1, ..., 𝒜_n}` (Section 4.1).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2407_18982

open Cslib.Crypto.Protocols.MPC Cslib.Crypto.Protocols.MPC.Beaver
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability

/-! ### Section 2.1: Fixed-point encoding and additive secret sharing -/

/-- Scaling factor `B = 2^L` for precision-`L` fixed-point encoding (Section 2.1, `main.tex:226`).
-/
@[expose] def fixedPointScale (L : ℕ) : ℝ := (2 : ℝ) ^ L

/-- Encode a real number `xF` into precision-`L` fixed-point integer `⌊2^L x_F⌉`
(Section 2.1, `main.tex:226`). -/
@[expose] noncomputable def fixedPointEncode (L : ℕ) (xF : ℝ) : ℤ :=
  round (fixedPointScale L * xF)

/-- Decode a fixed-point integer `x` back to the real approximation `x / 2^L`
(Section 2.1, `main.tex:226`). -/
@[expose] noncomputable def fixedPointDecode (L : ℕ) (x : ℤ) : ℝ :=
  (x : ℝ) / fixedPointScale L

/-- The fixed-point scale `2^L` is strictly positive for all `L : ℕ`. -/
theorem fixedPointScale_pos (L : ℕ) : 0 < fixedPointScale L := by
  unfold fixedPointScale
  positivity

/-- Fixed-point encoding followed by decoding incurs error at most `1 / (2 * 2^L)`
(Section 2.1, `main.tex:226`). -/
theorem fixedPointEncode_decode_error_le (L : ℕ) (xF : ℝ) :
    |fixedPointDecode L (fixedPointEncode L xF) - xF| ≤ 1 / (2 * fixedPointScale L) := by
  have hB : 0 < fixedPointScale L := fixedPointScale_pos L
  have hBne : fixedPointScale L ≠ 0 := ne_of_gt hB
  have hsub : fixedPointDecode L (fixedPointEncode L xF) - xF =
      ((round (fixedPointScale L * xF) : ℝ) - fixedPointScale L * xF) / fixedPointScale L := by
    simp only [fixedPointDecode, fixedPointEncode]
    field_simp [hBne]
  rw [hsub, abs_div, abs_of_pos hB, div_le_iff₀ hB]
  have hround : |fixedPointScale L * xF - (round (fixedPointScale L * xF) : ℝ)| ≤ 1 / 2 :=
    abs_sub_round (fixedPointScale L * xF)
  rw [abs_sub_comm] at hround
  calc |(round (fixedPointScale L * xF) : ℝ) - fixedPointScale L * xF|
      ≤ 1 / 2 := hround
    _ = 1 / (2 * fixedPointScale L) * fixedPointScale L := by field_simp [hBne]

/-- Canonical `(m + 1)`-party additive secret-sharing scheme over `ZMod Q` with uniform pads
(Section 2.1, `main.tex:222-226`), recalled from `CslibFrontier`. -/
noncomputable abbrev additiveUniformScheme (m Q : ℕ) [NeZero Q] :=
  additiveUniformAccessScheme m (ZMod Q)

/-- Reconstruction correctness for `(m + 1)`-party additive secret sharing over `ZMod Q`
(Section 2.1, `main.tex:224`), recalled from `CslibFrontier`. -/
theorem additiveSharing_reconstruct (m Q : ℕ)
    (r : Fin m → ZMod Q) (secret : ZMod Q)
    {s : Finset (Fin (m + 1))} (hs : (additiveAccessStructure m).authorized s) :
    additiveReconstruct s (fun j => additiveShare r secret j.1) = secret :=
  additiveReconstruct_share r secret hs

/-- Perfect privacy for any proper coalition in `(m + 1)`-party additive secret sharing over
`ZMod Q` (Section 2.1, `main.tex:224-226`), recalled from `CslibFrontier`. -/
theorem additiveSharing_perfect_privacy (m Q : ℕ) [NeZero Q]
    {s : Finset (Fin (m + 1))} (hs : ¬ (additiveAccessStructure m).authorized s)
    (secret : ZMod Q) :
    (additiveUniformScheme m Q).viewDist
        (PMF.uniformOfFintype (Fin m → ZMod Q)) s secret =
      PMF.uniformOfFintype (s → ZMod Q) :=
  additiveUniform_viewDist_eq m (ZMod Q) hs secret

/-! ### Section 2.2: Homomorphic linear operations and Algorithm 1 (Beaver multiplication) -/

/-- Additive homomorphism of secret shares: adding shares locally yields a sharing of the sum
without communication (Section 2.2, `main.tex:232-233`). -/
theorem additiveShareSum_add {R : Type*} [AddCommMonoid R] {m : ℕ}
    (x y : Fin m → R) :
    (∑ p : Fin m, (x p + y p)) = (∑ p : Fin m, x p) + ∑ p : Fin m, y p :=
  Finset.sum_add_distrib

/-- Scalar-multiplication homomorphism of additive shares: multiplying each party's share by a
public scalar `c` yields a sharing of `c * x` without communication
(Section 2.2, `main.tex:241-242`). -/
theorem additiveShareSum_smul {R : Type*} [Semiring R] {m : ℕ}
    (c : R) (x : Fin m → R) :
    (∑ p : Fin m, c * x p) = c * ∑ p : Fin m, x p :=
  (Finset.mul_sum Finset.univ x c).symm

/-- One party's additive share of a binary Beaver triple `(a, b, ab)`
(Algorithm 1, `main.tex:248-263`). -/
abbrev BeaverTripleShare := TripleShare

/-- Synchronous `m`-party binary Beaver multiplication protocol over `ZMod Q`
(Algorithm 1, `main.tex:248-263`), recalled from
`CslibFrontier.Crypto.Protocols.MPC.Beaver`. -/
abbrev binaryBeaverMulProtocol (Q m : ℕ) :=
  beaverMulProtocol Q m

/-- Output correctness of binary Beaver multiplication (Algorithm 1, `main.tex:248-263`),
recalled from `CslibFrontier.Crypto.Protocols.MPC.Beaver`. -/
theorem beaverMul_correct {Q m : ℕ} [NeZero Q] [NeZero m]
    (xy : Fin m → ZMod Q × ZMod Q)
    {res : ((i : Fin m) → PartyView (fun _ => ZMod Q × ZMod Q) (fun _ => Unit)
        (beaverMulSchedule Q m) i) × ((i : Fin m) → ZMod Q)}
    (hres : res ∈ ((binaryBeaverMulProtocol Q m).evalWith (beaverTripleWorld Q m) xy).support) :
    (∑ i : Fin m, res.2 i) = (∑ i : Fin m, (xy i).1) * (∑ i : Fin m, (xy i).2) :=
  sum_output_beaverMulProtocol xy hres

/-- Proper-coalition perfect semi-honest privacy of binary Beaver multiplication
(Algorithm 1, `main.tex:248-263`), recalled from `CslibFrontier.Crypto.Protocols.MPC.Beaver`. -/
theorem beaverMul_private (Q m : ℕ) [NeZero Q] :
    PerfectSemiHonestPrivateProper (binaryBeaverMulProtocol Q m) (beaverTripleWorld Q m)
      (sharedMulFunctionality m) (beaverMulSim Q m) :=
  perfectSemiHonestPrivateProper_beaverMul Q m

/-! ### Section 4.1: Multivariate Beaver tuple shares and Equations (1)–(2) -/

/-- Index type of nonempty subsets `S ⊆ Fin n`, indexing all elements of `𝒜_1 ∪ ⋯ ∪ 𝒜_n`. -/
abbrev NonemptySubset (n : ℕ) : Type :=
  { S : Finset (Fin n) // S.Nonempty }

/-- Index type of subsets `S ⊆ Fin n` of size `|S| ≥ 2`, indexing the higher-degree cross-terms
`𝒜_2 ∪ ⋯ ∪ 𝒜_n` in Section 4.1 (`main.tex:294-296`). -/
abbrev HigherSubset (n : ℕ) : Type :=
  { S : Finset (Fin n) // 2 ≤ S.card }

/-- Exact number of nonempty subsets of `Fin n` is `2^n - 1` (Section 4.1, `main.tex:338`). -/
theorem card_nonemptySubset (n : ℕ) : Fintype.card (NonemptySubset n) = 2 ^ n - 1 := by
  have h1 : Fintype.card (NonemptySubset n) =
      (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have heq : Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty) =
      (Finset.univ : Finset (Finset (Fin n))).erase ∅ := by
    ext S
    simp [Finset.nonempty_iff_ne_empty]
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]

/-- Exact number of higher-degree subsets `|S| ≥ 2` of `Fin n` is `2^n - 1 - n`. -/
theorem card_higherSubset (n : ℕ) : Fintype.card (HigherSubset n) = 2 ^ n - 1 - n := by
  rw [Fintype.card_subtype]
  have hpart : (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card)).card +
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1)).card +
      (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0)).card = 2 ^ n := by
    have hdisj1 : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card))
        (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1)) := by
      rw [Finset.disjoint_filter]
      intro S _ h2 h1
      omega
    have hdisj2 : Disjoint
        (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card) ∪
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1))
        (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0)) := by
      rw [Finset.disjoint_left]
      intro S hS h0
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hS h0
      omega
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2]
    have huniv :
        (Finset.univ.filter (fun S : Finset (Fin n) => 2 ≤ S.card) ∪
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1)) ∪
          Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = Finset.univ := by
      ext S
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    rw [huniv, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  have hcard0 : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0)).card = 1 := by
    have h0 : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 0) = {∅} := by
      ext S
      simp
    rw [h0, Finset.card_singleton]
  have hcard1 : (Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1)).card = n := by
    have h1 : Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1) =
        Finset.univ.image (fun k : Fin n => ({k} : Finset (Fin n))) := by
      ext S
      simp [Finset.card_eq_one, eq_comm]
    rw [h1, Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ,
      Fintype.card_fin]
  omega

/-- One party's preshared auxiliary tuple `{𝒜_1, ..., 𝒜_n}` for `n`-ary multivariate Beaver
multiplication over a ring `R` (Section 4.1, `main.tex:294-296`). -/
@[ext] structure MultivariateShare (R : Type) (n : ℕ) where
  /-- Party's additive shares of the `n` degree-1 random masks `a_1, ..., a_n` (`𝒜_1`). -/
  masks : Fin n → R
  /-- Party's additive shares of the cross-terms `∏_{j ∈ S} a_j` for every `S ⊆ Fin n` with
  `|S| ≥ 2` (`𝒜_2 ∪ ⋯ ∪ 𝒜_n`). -/
  crossTerms : HigherSubset n → R

/-- Equivalence between `MultivariateShare R n` and `(Fin n → R) × (HigherSubset n → R)`. -/
@[expose] def multivariateShareEquiv (R : Type) (n : ℕ) :
    MultivariateShare R n ≃ (Fin n → R) × (HigherSubset n → R) where
  toFun t := (t.masks, t.crossTerms)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDecidableEqMultivariateShare {R : Type} [DecidableEq R] {n : ℕ} :
    DecidableEq (MultivariateShare R n) :=
  (multivariateShareEquiv R n).decidableEq

instance instFintypeMultivariateShare {R : Type} [Fintype R] {n : ℕ} :
    Fintype (MultivariateShare R n) :=
  Fintype.ofEquiv _ (multivariateShareEquiv R n).symm

instance instInhabitedMultivariateShare {R : Type} [Inhabited R] {n : ℕ} :
    Inhabited (MultivariateShare R n) :=
  ⟨⟨fun _ => default, fun _ => default⟩⟩

/-- Total number of ring elements stored in one party's `MultivariateShare R n` is `2^n - 1`
(Section 4.1, `main.tex:338`). -/
theorem card_multivariateShare {R : Type} [Fintype R] (n : ℕ) :
    Fintype.card (MultivariateShare R n) = Fintype.card R ^ (2 ^ n - 1) := by
  rw [Fintype.card_congr (multivariateShareEquiv R n), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fun, Fintype.card_fin, card_higherSubset, ← pow_add]
  congr 1
  have hle : 1 + n ≤ 2 ^ n := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      omega
  omega

/-- Retrieve party's additive share of the monomial `∏_{j ∈ S} a_j` for any nonempty subset
`S ⊆ Fin n`, unifying `𝒜_1` (`|S| = 1`) and `𝒜_2 ∪ ⋯ ∪ 𝒜_n` (`|S| ≥ 2`). -/
@[expose] def MultivariateShare.shareOfSubset {R : Type} {n : ℕ}
    (t : MultivariateShare R n) (S : Finset (Fin n)) (hS : S.Nonempty) : R :=
  if h2 : 2 ≤ S.card then
    t.crossTerms ⟨S, h2⟩
  else
    t.masks (S.min' hS)

/-- On a singleton `{k}`, `shareOfSubset` returns the degree-1 mask share `t.masks k`. -/
@[simp] theorem MultivariateShare.shareOfSubset_singleton {R : Type} {n : ℕ}
    (t : MultivariateShare R n) (k : Fin n) :
    t.shareOfSubset {k} (Finset.singleton_nonempty k) = t.masks k := by
  simp [MultivariateShare.shareOfSubset]

/-- On a subset `S` with `2 ≤ S.card`, `shareOfSubset` returns `t.crossTerms ⟨S, hS⟩`. -/
@[simp] theorem MultivariateShare.shareOfSubset_of_two_le {R : Type} {n : ℕ}
    (t : MultivariateShare R n) {S : Finset (Fin n)} (hS : 2 ≤ S.card) :
    t.shareOfSubset S (Finset.card_pos.mp (by omega)) = t.crossTerms ⟨S, hS⟩ := by
  simp [MultivariateShare.shareOfSubset, hS]

/-- Party's local masked difference `[δ_k]_p = [x_k]_p - [a_k]_p` for all `k : Fin n`
(Section 4.1, Algorithm 2, `main.tex:296, 327`). -/
@[expose] def localMaskedDiff {R : Type} [Sub R] {n : ℕ}
    (x : Fin n → R) (t : MultivariateShare R n) : Fin n → R :=
  fun k => x k - t.masks k

/-- Party `p`'s local output share for `n`-ary multivariate Beaver multiplication given revealed
differences `δ : Fin n → R` and auxiliary tuple share `t : MultivariateShare R n`
(Equation (2) `\label{eqa:ss_prod}` and Algorithm 2 `\label{alg:multivariate_multiplication}`,
`main.tex:312-315, 334`). Party `0` adds the public product `∏ k, δ k`. -/
@[expose] def multivariateMulShare {R : Type} [CommRing R] {m n : ℕ}
    (p : Fin m) (δ : Fin n → R) (t : MultivariateShare R n) : R :=
  (if p.val = 0 then ∏ k : Fin n, δ k else 0) +
    ∑ S : NonemptySubset n, (∏ k ∈ S.1ᶜ, δ k) * t.shareOfSubset S.1 S.2

/-- Terms of `multivariateMulShare` excluding the top-degree full-subset share `S = Finset.univ`.
For `2 ≤ n`, `multivariateMulShare p δ t = multivariateBaseTerm p δ t + t.crossTerms ⟨univ, _⟩`. -/
@[expose] def multivariateBaseTerm {R : Type} [CommRing R] {m n : ℕ}
    (p : Fin m) (δ : Fin n → R) (t : MultivariateShare R n) : R :=
  (if p.val = 0 then ∏ k : Fin n, δ k else 0) +
    ∑ S ∈ Finset.univ.filter (fun S : NonemptySubset n => S.1 ≠ Finset.univ),
      (∏ k ∈ S.1ᶜ, δ k) * t.shareOfSubset S.1 S.2

/-- For `2 ≤ n`, `multivariateMulShare` decomposes into `multivariateBaseTerm` (which does not
depend on `t.crossTerms ⟨Finset.univ, _⟩`) plus the top-degree share `t.crossTerms ⟨univ, _⟩`. -/
theorem multivariateMulShare_eq_baseTerm_add_top {R : Type} [CommRing R] {m n : ℕ}
    (hn : 2 ≤ n) (p : Fin m) (δ : Fin n → R) (t : MultivariateShare R n) :
    multivariateMulShare p δ t =
      multivariateBaseTerm p δ t +
        t.crossTerms ⟨Finset.univ, by simpa using hn⟩ := by
  have huniv_ne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.card_pos.mp (by simpa using (by omega : 0 < n))
  let topSub : NonemptySubset n := ⟨Finset.univ, huniv_ne⟩
  have hfilter : Finset.univ.filter (fun S : NonemptySubset n => S.1 ≠ Finset.univ) =
      Finset.univ.erase topSub := by
    ext S
    simp [topSub, Subtype.ext_iff]
  unfold multivariateMulShare multivariateBaseTerm
  rw [hfilter, add_assoc]
  congr 1
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ topSub)]
  congr 1
  simp [topSub, MultivariateShare.shareOfSubset, hn]

/-- `multivariateBaseTerm` depends only on `t.masks` and the proper higher cross-terms (`S ≠ univ`),
ignoring `t.crossTerms ⟨Finset.univ, _⟩`. -/
theorem multivariateBaseTerm_congr {R : Type} [CommRing R] {m n : ℕ}
    (p : Fin m) (δ : Fin n → R) {t₁ t₂ : MultivariateShare R n}
    (hmasks : t₁.masks = t₂.masks)
    (hproper : ∀ S : HigherSubset n, S.1 ≠ Finset.univ → t₁.crossTerms S = t₂.crossTerms S) :
    multivariateBaseTerm p δ t₁ = multivariateBaseTerm p δ t₂ := by
  unfold multivariateBaseTerm
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have hne : S.1 ≠ Finset.univ := (Finset.mem_filter.mp hS).2
  congr 1
  unfold MultivariateShare.shareOfSubset
  split_ifs with h2
  · exact hproper ⟨S.1, h2⟩ hne
  · rw [hmasks]

/-- Equation (1) (`\label{eqa:raw_prod}`, `main.tex:298-305`): algebraic expansion of
`∏_{k : Fin n} x_k = ∏_{k : Fin n} (δ_k + a_k)` as the sum over all subsets `S ⊆ Fin n` of
`(∏_{k ∈ Sᶜ} δ_k) * (∏_{j ∈ S} a_j)`. -/
theorem prod_eq_sum_subsets {R : Type*} [CommRing R] {n : ℕ} (x a : Fin n → R) :
    (∏ k : Fin n, x k) =
      (∏ k : Fin n, (x k - a k)) +
        ∑ S : NonemptySubset n, (∏ k ∈ S.1ᶜ, (x k - a k)) * (∏ j ∈ S.1, a j) := by
  have hexpand : (∏ k : Fin n, x k) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powerset,
        (∏ j ∈ S, a j) * (∏ k ∈ Finset.univ \ S, (x k - a k)) := by
    have hrewrite : (∏ k : Fin n, x k) = ∏ k ∈ Finset.univ, (a k + (x k - a k)) :=
      Finset.prod_congr rfl fun k _ => by ring
    rw [hrewrite, Finset.prod_add]
  rw [hexpand]
  have hmem : (∅ : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powerset :=
    Finset.empty_mem_powerset _
  rw [← Finset.add_sum_erase _ _ hmem]
  have hzero : (∏ j ∈ (∅ : Finset (Fin n)), a j) *
      (∏ k ∈ Finset.univ \ ∅, (x k - a k)) = ∏ k : Fin n, (x k - a k) := by
    simp
  rw [hzero]
  congr 1
  refine Finset.sum_bij
    (fun S hS => ⟨S, Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun S₁ _ S₂ _ h => congrArg Subtype.val h)
    (fun S _ => ⟨S.1, Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp S.2,
      Finset.mem_powerset.mpr (Finset.subset_univ S.1)⟩, rfl⟩)
    (fun S _ => ?_)
  rw [mul_comm, Finset.compl_eq_univ_sdiff]

/-- Sum of `multivariateMulShare` across all `m` parties (`m > 0`). -/
theorem sum_multivariateMulShare {R : Type} [CommRing R] {m n : ℕ} [NeZero m]
    (δ : Fin n → R) (t : Fin m → MultivariateShare R n) :
    (∑ p : Fin m, multivariateMulShare p δ (t p)) =
      (∏ k : Fin n, δ k) +
        ∑ S : NonemptySubset n,
          (∏ k ∈ S.1ᶜ, δ k) * ∑ p : Fin m, (t p).shareOfSubset S.1 S.2 := by
  simp only [multivariateMulShare, Fin.val_eq_zero_iff, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.mul_sum]

/-- Predicate asserting that an `m`-party tuple of `MultivariateShare R n` satisfies the
multiplicative cross-term relations: for every `S ⊆ Fin n` with `|S| ≥ 2`,
`∑ p, (t p).crossTerms S = ∏ k ∈ S, (∑ p, (t p).masks k)`. -/
@[expose] def IsValidMultivariateTuple {R : Type} [CommRing R] {m n : ℕ}
    (t : Fin m → MultivariateShare R n) : Prop :=
  ∀ S : HigherSubset n,
    (∑ p : Fin m, (t p).crossTerms S) = ∏ k ∈ S.1, (∑ p : Fin m, (t p).masks k)

/-- For a valid multivariate Beaver tuple `t`, every nonempty subset `S ⊆ Fin n` (including
singletons) reconstructs to `∏ k ∈ S, (∑ p, (t p).masks k)`. -/
theorem sum_shareOfSubset_of_valid {R : Type} [CommRing R] {m n : ℕ}
    {t : Fin m → MultivariateShare R n} (ht : IsValidMultivariateTuple t)
    (S : Finset (Fin n)) (hS : S.Nonempty) :
    (∑ p : Fin m, (t p).shareOfSubset S hS) = ∏ k ∈ S, (∑ p : Fin m, (t p).masks k) := by
  unfold MultivariateShare.shareOfSubset
  split_ifs with h2
  · exact ht ⟨S, h2⟩
  · have hcard : S.card = 1 := by
      have hpos : 0 < S.card := Finset.card_pos.mpr hS
      omega
    obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
    simp

/-- Equation (2) (`\label{eqa:ss_prod}`, `main.tex:309-315`) and algebraic correctness of
Algorithm 2 (`\label{alg:multivariate_multiplication}`, `main.tex:318-336`): when `t` is a valid
multivariate Beaver tuple and `δ = ∑ p, localMaskedDiff (x p) (t p)`, the output shares sum to
`∏ k : Fin n, (∑ p : Fin m, x p k)`. -/
theorem sum_multivariateMulShare_eq_prod {R : Type} [CommRing R] {m n : ℕ} [NeZero m]
    (x : Fin m → Fin n → R) (t : Fin m → MultivariateShare R n)
    (ht : IsValidMultivariateTuple t) :
    (∑ p : Fin m, multivariateMulShare p (∑ q : Fin m, localMaskedDiff (x q) (t q)) (t p)) =
      ∏ k : Fin n, (∑ p : Fin m, x p k) := by
  rw [sum_multivariateMulShare]
  have hδ : (∑ q : Fin m, localMaskedDiff (x q) (t q)) =
      fun k => (∑ p : Fin m, x p k) - (∑ p : Fin m, (t p).masks k) := by
    ext k
    simp [localMaskedDiff, Finset.sum_sub_distrib]
  rw [hδ]
  have hsub : ∀ S : NonemptySubset n,
      (∑ p : Fin m, (t p).shareOfSubset S.1 S.2) =
        ∏ j ∈ S.1, (∑ p : Fin m, (t p).masks j) :=
    fun S => sum_shareOfSubset_of_valid ht S.1 S.2
  simp_rw [hsub]
  exact (prod_eq_sum_subsets (fun k => ∑ p : Fin m, x p k)
    (fun k => ∑ p : Fin m, (t p).masks k)).symm

/-- Exact specialization of `multivariateMulShare` at `n = 2` to `CslibFrontier`'s binary
`beaverMulShare` (Algorithm 1 vs. Algorithm 2). -/
theorem multivariateMulShare_two_eq_beaverMulShare {R : Type} [CommRing R] {m : ℕ}
    (p : Fin m) (δ : Fin 2 → R) (t : MultivariateShare R 2) :
    multivariateMulShare p δ t =
      beaverMulShare p (δ 0, δ 1)
        ⟨t.masks 0, t.masks 1, t.crossTerms ⟨Finset.univ, by decide⟩⟩ := by
  let s0 : NonemptySubset 2 := ⟨{0}, Finset.singleton_nonempty 0⟩
  let s1 : NonemptySubset 2 := ⟨{1}, Finset.singleton_nonempty 1⟩
  let s01 : NonemptySubset 2 := ⟨Finset.univ, ⟨0, Finset.mem_univ 0⟩⟩
  have huniv : (Finset.univ : Finset (NonemptySubset 2)) = {s0, s1, s01} := by
    ext ⟨S, hS⟩
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff, s0, s1, s01]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right
      ext a; fin_cases a <;> simp [h0, h1]
    · left
      ext a; fin_cases a <;> simp [h0, h1]
    · right; left
      ext a; fin_cases a <;> simp [h0, h1]
    · exfalso
      obtain ⟨a, ha⟩ := hS
      fin_cases a
      · exact h0 ha
      · exact h1 ha
  have hne01 : s0 ≠ s1 := by decide
  have hne001 : s0 ≠ s01 := by decide
  have hne101 : s1 ≠ s01 := by decide
  unfold multivariateMulShare beaverMulShare
  rw [huniv, Finset.sum_insert (by simp [hne01, hne001]),
    Finset.sum_insert (by simp [hne101]), Finset.sum_singleton]
  have hc0 : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hc1 : ({1} : Finset (Fin 2))ᶜ = {0} := by decide
  have hc01 : (Finset.univ : Finset (Fin 2))ᶜ = ∅ := by decide
  have h2 : (2 : ℕ) ≤ (Finset.univ : Finset (Fin 2)).card := by decide
  have hsh0 : t.shareOfSubset {0} (Finset.singleton_nonempty 0) = t.masks 0 :=
    t.shareOfSubset_singleton 0
  have hsh1 : t.shareOfSubset {1} (Finset.singleton_nonempty 1) = t.masks 1 :=
    t.shareOfSubset_singleton 1
  have hsh01 : t.shareOfSubset Finset.univ ⟨0, Finset.mem_univ 0⟩ =
      t.crossTerms ⟨Finset.univ, h2⟩ :=
    t.shareOfSubset_of_two_le h2
  simp only [s0, s1, s01, hc0, hc1, hc01, hsh0, hsh1, hsh01, Fin.prod_univ_two,
    Finset.prod_singleton, Finset.prod_empty, one_mul]
  ring

end Papers.arxiv_2407_18982
