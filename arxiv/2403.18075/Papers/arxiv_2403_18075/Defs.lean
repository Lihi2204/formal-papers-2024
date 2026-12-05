module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import PaperLib.NumberTheory.MultipleZeta.EulerSum
public import PaperLib.NumberTheory.MultipleZeta.FiniteBernoulli
public import PaperLib.NumberTheory.Supercongruence.MorleyCongruence
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.Real.Pi.Leibniz

/-!
# Core Definitions for Finite and Symmetric Euler Sums and Multiple $T$-Values

This module defines the fundamental objects of Jianqiang Zhao, *Finite and Symmetric Euler Sums and
Finite and Symmetric (Alternating) Multiple $T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024,
13(4), 210), directly over the canonical Kontsevich--Kaneko--Zagier ring
`MultipleZeta.KanekoZagierRing` ($\mathcal{A}$) and signed index type `MultipleZeta.SignedIndex`
($\mathbb{D} = \mathbb{N}_+ \sqcup \overline{\mathbb{N}_+}$):

1. Special constants in $\mathcal{A}$: the Fermat quotient $\mathtt{q}_2$, the prime-parity sign
   $(-1)^{p'}$, and the finite Catalan constant $G_{\mathcal{A}}$.
2. Finite Euler sums $\zeta_{\mathcal{A}}(\mathbf{s}) \in \mathcal{A}$, finite multiple $T$- and
   $S$-values $T_{\mathcal{A}}(\mathbf{s}), S_{\mathcal{A}}(\mathbf{s}) \in \mathcal{A}$, and
   their sign-sum expansions.
3. Alternating multiple $T$-values $T(\mathbf{s}; \boldsymbol{\sigma}) \in \mathbb{R}$ and finite
   alternating multiple $T$- and $S$-values
   $T_{\mathcal{A}}(\mathbf{s}; \boldsymbol{\sigma}),
   S_{\mathcal{A}}(\mathbf{s}; \boldsymbol{\sigma}) \in \mathcal{A}$.
4. The three-letter word algebra $\mathbb{Q}\langle \mathtt{y}_0, \mathtt{y}_1, \mathtt{y}_{-1}
   \rangle$, conversion maps $\mathbf{p}, \mathbf{q}$, reversal involution $\tau$, shuffle product
   $\shuffle$, and weight subspaces $\mathsf{FES}_w$, $\mathsf{ES}_w$, $\mathsf{FMTV}_w$, and
   $\mathsf{FAMTV}_w$.

## Main declarations

- `fermatQuotientTwo`, `negOneHalfPrime`, `finiteCatalan`
- `finiteEulerSum`, `finiteMultipleT`, `finiteMultipleS`, `finiteMultipleT_eq_sum_signs`,
  `finiteMultipleS_eq_sum_signs`
- `altMultipleT`, `altMultipleT_nil`, `altMultipleT_singleton_neg_one`, `altMultipleT_eq_tsum`,
  `finiteAltMultipleT`, `finiteAltMultipleS`
- `Letter3`, `Word3`, `WordAlg3`, `IsAdmissibleTailWord`, `IsUnsignedWord`, `wordOfSignedList`,
  `signedListOfWord`, `wordToIntegral`, `wordToSeries`, `tauRev`, `wordShuffle3`, `algShuffle3`
- `finiteEulerSumWord`, `finiteAltMultipleTWord`, `finiteEulerSumLin`, `finiteAltMultipleTLin`
- `fesSubspace`, `esSubspace`, `fmtvSubspace`, `famtvSubspace`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.18075v1`, Sections 1--4):
- Equations `\eqref{defn:MTV}`, `\eqref{equ:poormanA}`, `\eqref{equ:betaw}`,
  `\eqref{equ:FermatQ2}`
- Section 2: $F_{\mathcal{A}}(\mathbf{s})$ and sign-sum expansion (lines 289--297)
- Section 3: $T(\mathbf{s}; \boldsymbol{\sigma})$, $\mathbf{p}, \mathbf{q}$ (`\eqref{equ:bfp}`,
  `\eqref{equ:bfq}`), word algebras $\mathfrak{A}_j^1, \mathfrak{T}_j^1$, $\tau$,
  $T_{\mathcal{A}}(\mathbf{w})$
- Section 4: finite Catalan constant $G_{\mathcal{A}}$ (line 1034)
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

/-! ### Section 1: Special Elements in the Kontsevich--Kaneko--Zagier Ring -/

section Constants

/-- Primewise representation of rational scalar multiplication on `KanekoZagierRing`. -/
theorem rat_smul_mkKanekoZagier (q : ℚ) (f : ∀ p : Nat.Primes, ZMod p.1) :
    q • mkKanekoZagier f =
      mkKanekoZagier fun p ↦
        let : Fact p.1.Prime := ⟨p.2⟩
        (q : ZMod p.1) * f p := by
  conv_lhs =>
    rw [Algebra.smul_def, ← Rat.num_div_den q,
      algebraMap_rat_div_kanekoZagierRing q.num q.den_nz, ← map_mul]
  congr 1

/-- The Fermat quotient element $\mathtt{q}_2 = ((2^{p-1} - 1)/p \bmod p)_{3 \le p \in \mathcal{P}}
\in \mathcal{A}$ (`\eqref{equ:FermatQ2}`). -/
noncomputable def fermatQuotientTwo : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    if 3 ≤ p.1 then (((2 ^ (p.1 - 1) - 1) / p.1 : ℕ) : ZMod p.1) else 0

lemma fermatQuotientTwo_def :
    fermatQuotientTwo = mkKanekoZagier fun p ↦
      if 3 ≤ p.1 then (((2 ^ (p.1 - 1) - 1) / p.1 : ℕ) : ZMod p.1) else 0 := rfl

/-- Agreement of `fermatQuotientTwo` with `NumberTheory.fermatQuotientRat p 2` for odd primes
$p \ge 3$. -/
theorem fermatQuotientTwo_eq_mkKanekoZagier_rat :
    fermatQuotientTwo = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      if 3 ≤ p.1 then (NumberTheory.fermatQuotientRat p.1 2 : ZMod p.1) else 0 := by
  rw [fermatQuotientTwo_def]
  congr 1; funext p
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  split_ifs with hp3
  · have h1 : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow _ _ (by decide)
    have hdvd : p ∣ 2 ^ (p - 1) - 1 := by
      have hflt := ZMod.pow_card_sub_one_eq_one (p := p) (a := (2 : ZMod p)) (by
        intro h0
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
        have := Nat.le_of_dvd (by decide) hd; omega)
      rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_one, hflt, sub_self]
    rw [NumberTheory.fermatQuotientRat_def]
    obtain ⟨q, hq⟩ := hdvd
    have hq_rat : ((2 : ℚ) ^ (p - 1) - 1) / (p : ℚ) = (q : ℚ) := by
      rw [div_eq_iff (Nat.cast_ne_zero.mpr hp.ne_zero)]
      have hnat : ((2 ^ (p - 1) - 1 : ℕ) : ℚ) = ((p * q : ℕ) : ℚ) := congrArg Nat.cast hq
      simpa [Nat.cast_sub h1, mul_comm] using hnat
    rw [hq, Nat.mul_div_cancel_left q hp.pos]
    have hcast := congrArg (Rat.cast (K := ZMod p)) hq_rat.symm
    simpa using hcast
  · rfl

/-- The prime-parity sign element $(-1)^{p'} = ((-1)^{(p-1)/2} \bmod p)_{3 \le p \in \mathcal{P}}
\in \mathcal{A}$. -/
noncomputable def negOneHalfPrime : KanekoZagierRing :=
  mkKanekoZagier fun p ↦ if 3 ≤ p.1 then ((-1 : ZMod p.1) ^ ((p.1 - 1) / 2)) else 0

lemma negOneHalfPrime_def :
    negOneHalfPrime =
      mkKanekoZagier fun p ↦ if 3 ≤ p.1 then ((-1 : ZMod p.1) ^ ((p.1 - 1) / 2)) else 0 := rfl

@[simp, grind =]
theorem negOneHalfPrime_sq : negOneHalfPrime ^ 2 = 1 := by
  rw [negOneHalfPrime_def, sq, ← map_mul]
  refine mkKanekoZagier_eq_of_forall_gt 3 fun p hp3 ↦ ?_
  simp only [Pi.mul_apply, Pi.one_apply, Nat.le_of_lt hp3, ↓reduceIte, ← pow_add, ← two_mul,
    even_two_mul ((p.1 - 1) / 2) |>.neg_one_pow]

/-- The finite Catalan constant $G_{\mathcal{A}} = (E_{p-3}/2 \bmod p)_{3 < p \in \mathcal{P}}
\in \mathcal{A}$, where $E_n$ is the $n$-th Euler number `_root_.eulerNumber n`. -/
noncomputable def finiteCatalan : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    if 3 < p.1 then ((_root_.eulerNumber (p.1 - 3) : ℚ) : ZMod p.1) / 2 else 0

lemma finiteCatalan_def :
    finiteCatalan = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      if 3 < p.1 then ((_root_.eulerNumber (p.1 - 3) : ℚ) : ZMod p.1) / 2 else 0 := rfl

end Constants

/-! ### Section 2: Finite Euler Sums and Finite Multiple $T$- and $S$-Values -/

section FiniteSums

/-- Strictly descending bounded index tuples $M > n_0 > n_1 > \dots > n_{d-1} > 0$ of length $d$,
matching Zhao's descending convention $p > n_1 > \dots > n_d > 0$. -/
abbrev DescBoundedTuple (M d : ℕ) : Type :=
  {n : Fin d → ℕ // StrictAnti n ∧ ∀ j : Fin d, 0 < n j ∧ n j < M}

/-- Canonical bijection between $d$-element subsets of $(0, M)$ and strictly descending tuples
$M > n_0 > \dots > n_{d-1} > 0$. -/
def descBoundedTupleEquiv (M d : ℕ) :
    {S : Finset ℕ // S ∈ Finset.powersetCard d (Finset.Ioo 0 M)} ≃ DescBoundedTuple M d where
  toFun S :=
    ⟨fun j ↦ S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 j.rev,
      fun i j hij ↦ (S.1.orderEmbOfFin _).strictMono (Fin.rev_lt_rev.mpr hij),
      fun j ↦ Finset.mem_Ioo.mp ((Finset.mem_powersetCard.mp S.2).1
        (Finset.orderEmbOfFin_mem S.1 _ j.rev))⟩
  invFun n :=
    ⟨Finset.univ.image n.1, Finset.mem_powersetCard.mpr
      ⟨fun x hx ↦ by
        rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
        exact Finset.mem_Ioo.mpr (n.2.2 j),
       by rw [Finset.card_image_of_injective _ n.2.1.injective, Finset.card_fin]⟩⟩
  left_inv S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem S.1 _ j.rev
    · intro hx
      have hrange : x ∈ Set.range (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hrange with ⟨k, rfl⟩
      exact ⟨k.rev, by rw [Fin.rev_rev]⟩
  right_inv n := by
    apply Subtype.ext; funext j
    have hcard : (Finset.univ.image n.1).card = d := by
      rw [Finset.card_image_of_injective _ n.2.1.injective, Finset.card_fin]
    have huniq := Finset.orderEmbOfFin_unique hcard
      (f := fun i : Fin d ↦ n.1 i.rev) (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun i₁ i₂ hij ↦ n.2.1 (Fin.rev_lt_rev.mpr hij))
    simpa only [Fin.rev_rev] using (congrFun huniq j.rev).symm

noncomputable instance instFintypeDescBoundedTuple (M d : ℕ) : Fintype (DescBoundedTuple M d) :=
  Fintype.ofEquiv _ (descBoundedTupleEquiv M d)

/-- Cast the sign $\pm 1$ of a `SignedIndex` into an arbitrary ring $R$. -/
def signedIndexRingSign (R : Type*) [Ring R] : SignedIndex → R
  | .pos _ => 1
  | .neg _ => -1

lemma signedIndexRingSign_def (R : Type*) [Ring R] (x : SignedIndex) :
    signedIndexRingSign R x = match x with | .pos _ => 1 | .neg _ => -1 := rfl

/-- Finite $p$-truncated alternating multiple harmonic sum
$\zeta_p(\mathbf{s}) = \sum_{p > n_1 > \dots > n_d > 0} \prod_{j=1}^d
  \frac{\mathrm{sgn}(s_j)^{n_j}}{n_j^{|s_j|}} \in K$
over a field $K$. -/
noncomputable def descTruncatedEulerSum (K : Type*) [Field K] (M : ℕ) (s : List SignedIndex) : K :=
  ∑ n : DescBoundedTuple M s.length,
    ∏ j : Fin s.length,
      ((signedIndexRingSign K s[j]) ^ (n.1 j)) / ((n.1 j : K) ^ (s[j].abs : ℕ))

lemma descTruncatedEulerSum_def (K : Type*) [Field K] (M : ℕ) (s : List SignedIndex) :
    descTruncatedEulerSum K M s =
      ∑ n : DescBoundedTuple M s.length,
        ∏ j : Fin s.length,
          ((signedIndexRingSign K s[j]) ^ (n.1 j)) / ((n.1 j : K) ^ (s[j].abs : ℕ)) := rfl

@[simp, grind =]
theorem descTruncatedEulerSum_nil (K : Type*) [Field K] (M : ℕ) :
    descTruncatedEulerSum K M [] = 1 := by
  rw [descTruncatedEulerSum_def]
  have hprod : ∀ n : DescBoundedTuple M ([] : List SignedIndex).length,
      (∏ j : Fin ([] : List SignedIndex).length,
        ((signedIndexRingSign K ([] : List SignedIndex)[j]) ^ (n.1 j)) /
          ((n.1 j : K) ^ (([] : List SignedIndex)[j].abs : ℕ))) = 1 :=
    fun _ ↦ Finset.prod_eq_one fun j _ ↦ Fin.elim0 j
  simp_rw [hprod]
  have hcard : Fintype.card (DescBoundedTuple M 0) = 1 := by
    rw [← Fintype.card_congr (descBoundedTupleEquiv M 0)]
    simp
  rw [Finset.sum_const, Finset.card_univ, List.length_nil, hcard, one_smul]

/-- Finite Euler sum $\zeta_{\mathcal{A}}(s_1, \dots, s_d) \in \mathcal{A}$ for a tuple of signed
positive indices $\mathbf{s} \in \mathbb{D}^d$ (`MultipleZeta.SignedIndex`). -/
noncomputable def finiteEulerSum (s : List SignedIndex) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    descTruncatedEulerSum (ZMod p.1) p.1 s

lemma finiteEulerSum_def (s : List SignedIndex) :
    finiteEulerSum s = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      descTruncatedEulerSum (ZMod p.1) p.1 s := rfl

@[simp, grind =]
theorem finiteEulerSum_nil : finiteEulerSum [] = 1 := by
  rw [finiteEulerSum_def]
  simp only [descTruncatedEulerSum_nil]
  rfl

/-- Bridge between `finiteEulerSum` on positive indices and `MultipleZeta.finiteMultipleZetaList`
(reversing the tuple to match `MultipleZeta`'s ascending index convention). -/
theorem finiteEulerSum_map_pos_eq_finiteMultipleZetaList (s : List ℕ+) :
    finiteEulerSum (s.map SignedIndex.pos) =
      finiteMultipleZetaList (s.map PNat.val).reverse := by
  rw [finiteEulerSum_def, finiteMultipleZetaList_eq_mkKanekoZagier]
  congr 1; funext p
  let : Fact p.1.Prime := ⟨p.2⟩
  rw [descTruncatedEulerSum_def, intervalMultipleHarmonicSum_def, ← Finset.univ_eq_attach]
  have hlen : (s.map SignedIndex.pos).length = (s.map PNat.val).reverse.length := by simp
  let e1 : {S : Finset ℕ // S ∈ Finset.powersetCard (s.map SignedIndex.pos).length
      (Finset.Ioo 0 p.1)} ≃
      {S : Finset ℕ // S ∈ Finset.powersetCard (s.map PNat.val).reverse.length
        (Finset.Ioo 0 p.1)} :=
    ⟨fun S ↦ ⟨S.1, hlen ▸ S.2⟩, fun S ↦ ⟨S.1, hlen.symm ▸ S.2⟩,
      fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
  rw [← Fintype.sum_equiv
    ((descBoundedTupleEquiv p.1 (s.map SignedIndex.pos).length).symm.trans e1)]
  intro n
  dsimp only [Equiv.trans_apply, e1, descBoundedTupleEquiv, Equiv.symm_mk, Equiv.coe_fn_mk]
  let ep : Fin (s.map SignedIndex.pos).length ≃ Fin (s.map PNat.val).reverse.length :=
    Fin.revPerm.trans (finCongr hlen)
  rw [← Fintype.prod_equiv ep]
  intro j
  dsimp only [ep, Equiv.trans_apply]
  have hidx : (s.map PNat.val).length - 1 - (Fin.cast hlen j.rev).1 = j.1 := by
    simp only [Fin.val_cast, Fin.val_rev, List.length_map]
    have hj : j.1 < s.length := by simpa using j.2
    omega
  have hn :
      ((Finset.univ.image n.1).orderEmbOfFin
        (by rw [Finset.card_image_of_injective _ n.2.1.injective, Finset.card_fin]; exact hlen))
        (Fin.cast hlen j.rev) = n.1 j := by
    have hcard2 : (Finset.univ.image n.1).card = (s.map PNat.val).reverse.length := by
      rw [Finset.card_image_of_injective _ n.2.1.injective, Finset.card_fin]
      exact hlen
    have huniq := Finset.orderEmbOfFin_unique hcard2
      (f := fun i : Fin (s.map PNat.val).reverse.length ↦
        n.1 ⟨(s.map SignedIndex.pos).length - 1 - i.1, by omega⟩)
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      (fun i₁ i₂ hij ↦ n.2.1 (by simp only [Fin.mk_lt_mk]; omega))
    have hev := congrFun huniq (Fin.cast hlen j.rev)
    dsimp only [Fin.val_cast, Fin.val_rev] at hev
    have hsub :
        (s.map SignedIndex.pos).length - 1 - ((s.map SignedIndex.pos).length - (j.1 + 1)) =
          j.1 := by
      omega
    simpa only [hsub, Fin.eta] using hev.symm
  simp only [finCongr_apply, Fin.revPerm_apply, Fin.getElem_fin, List.getElem_map,
    signedIndexRingSign, one_pow, one_div, SignedIndex.pos_abs, List.getElem_reverse, hidx]
  exact congrArg (fun x : ℕ ↦ (((x : ZMod p.1) ^ (s[j.1] : ℕ))⁻¹)) hn.symm

/-- Parity condition for multiple $T$-values: $n_j \equiv d - j \pmod 2$ for $0$-indexed
$j \in \{0, \dots, d-1\}$ (matching $n_{j+1} \equiv d - (j + 1) + 1 = d - j \pmod 2$). -/
def IsMultipleTParity {d : ℕ} (n : Fin d → ℕ) : Prop :=
  ∀ j : Fin d, n j % 2 = (d - j.1) % 2

lemma IsMultipleTParity_def {d : ℕ} (n : Fin d → ℕ) :
    IsMultipleTParity n ↔ ∀ j : Fin d, n j % 2 = (d - j.1) % 2 := Iff.rfl

/-- Parity condition for multiple $S$-values: $n_j \equiv d - j - 1 \pmod 2$ for $0$-indexed
$j \in \{0, \dots, d-1\}$ (matching $n_{j+1} \equiv d - (j + 1) \pmod 2$). -/
def IsMultipleSParity {d : ℕ} (n : Fin d → ℕ) : Prop :=
  ∀ j : Fin d, n j % 2 = (d - j.1 - 1) % 2

lemma IsMultipleSParity_def {d : ℕ} (n : Fin d → ℕ) :
    IsMultipleSParity n ↔ ∀ j : Fin d, n j % 2 = (d - j.1 - 1) % 2 := Iff.rfl

instance instDecidablePredIsMultipleTParity (d : ℕ) :
    DecidablePred (@IsMultipleTParity d) := fun _ ↦ Fintype.decidableForallFintype

instance instDecidablePredIsMultipleSParity (d : ℕ) :
    DecidablePred (@IsMultipleSParity d) := fun _ ↦ Fintype.decidableForallFintype

/-- Primewise truncated multiple $T$-value
$T_p(s_1, \dots, s_d) = \sum_{\substack{p > n_1 > \dots > n_d > 0 \\ n_j \equiv d-j+1 \pmod 2}}
  \prod_{j=1}^d n_j^{-s_j} \in K$. -/
noncomputable def descTruncatedMultipleT (K : Type*) [Field K] (M : ℕ) (s : List ℕ) : K :=
  ∑ n : DescBoundedTuple M s.length with IsMultipleTParity n.1,
    ∏ j : Fin s.length, (((n.1 j : K) ^ s[j])⁻¹)

lemma descTruncatedMultipleT_def (K : Type*) [Field K] (M : ℕ) (s : List ℕ) :
    descTruncatedMultipleT K M s =
      ∑ n : DescBoundedTuple M s.length with IsMultipleTParity n.1,
        ∏ j : Fin s.length, (((n.1 j : K) ^ s[j])⁻¹) := rfl

/-- Primewise truncated multiple $S$-value
$S_p(s_1, \dots, s_d) = \sum_{\substack{p > n_1 > \dots > n_d > 0 \\ n_j \equiv d-j \pmod 2}}
  \prod_{j=1}^d n_j^{-s_j} \in K$. -/
noncomputable def descTruncatedMultipleS (K : Type*) [Field K] (M : ℕ) (s : List ℕ) : K :=
  ∑ n : DescBoundedTuple M s.length with IsMultipleSParity n.1,
    ∏ j : Fin s.length, (((n.1 j : K) ^ s[j])⁻¹)

lemma descTruncatedMultipleS_def (K : Type*) [Field K] (M : ℕ) (s : List ℕ) :
    descTruncatedMultipleS K M s =
      ∑ n : DescBoundedTuple M s.length with IsMultipleSParity n.1,
        ∏ j : Fin s.length, (((n.1 j : K) ^ s[j])⁻¹) := rfl

/-- Finite multiple $T$-value $T_{\mathcal{A}}(s_1, \dots, s_d) \in \mathcal{A}$. -/
noncomputable def finiteMultipleT (s : List ℕ) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    descTruncatedMultipleT (ZMod p.1) p.1 s

/-- Finite multiple $S$-value $S_{\mathcal{A}}(s_1, \dots, s_d) \in \mathcal{A}$. -/
noncomputable def finiteMultipleS (s : List ℕ) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    descTruncatedMultipleS (ZMod p.1) p.1 s

lemma finiteMultipleT_def (s : List ℕ) :
    finiteMultipleT s = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      descTruncatedMultipleT (ZMod p.1) p.1 s := rfl

lemma finiteMultipleS_def (s : List ℕ) :
    finiteMultipleS s = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      descTruncatedMultipleS (ZMod p.1) p.1 s := rfl

/-- Attaching signs $\boldsymbol{\sigma} : \mathrm{Fin}\,d \to \{\pm 1\}$ to a positive tuple
$s : \mathrm{List}\,\mathbb{N}_+$. -/
def signedListOfSigns (s : List ℕ+) (σ : Fin s.length → Bool) : List SignedIndex :=
  List.ofFn fun j : Fin s.length ↦ if σ j then .neg s[j] else .pos s[j]

lemma signedListOfSigns_def (s : List ℕ+) (σ : Fin s.length → Bool) :
    signedListOfSigns s σ =
      List.ofFn fun j : Fin s.length ↦ if σ j then .neg s[j] else .pos s[j] := rfl

/-- Sign factor for $T$: $\prod_{2 \mid d - 1 - j} \sigma_j$ (matching $2 \mid d - (j + 1)$ for
$0$-indexed $j \in \{0, \dots, d-1\}$). -/
def tSignWeight {d : ℕ} (σ : Fin d → Bool) : ℚ :=
  ∏ j : Fin d, if (d - 1 - j.1) % 2 = 0 then (if σ j then -1 else 1) else 1

lemma tSignWeight_def {d : ℕ} (σ : Fin d → Bool) :
    tSignWeight σ = ∏ j : Fin d, if (d - 1 - j.1) % 2 = 0 then (if σ j then -1 else 1) else 1 :=
  rfl

/-- Sign factor for $S$: $\prod_{2 \nmid d - 1 - j} \sigma_j$ (matching $2 \nmid d - (j + 1)$ for
$0$-indexed $j \in \{0, \dots, d-1\}$). -/
def sSignWeight {d : ℕ} (σ : Fin d → Bool) : ℚ :=
  ∏ j : Fin d, if (d - 1 - j.1) % 2 = 1 then (if σ j then -1 else 1) else 1

lemma sSignWeight_def {d : ℕ} (σ : Fin d → Bool) :
    sSignWeight σ = ∏ j : Fin d, if (d - 1 - j.1) % 2 = 1 then (if σ j then -1 else 1) else 1 :=
  rfl

private lemma fintype_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [AddCommMonoid γ]
    (f : α → β → γ) :
    (∑ a : α, ∑ b : β, f a b) = ∑ b : β, ∑ a : α, f a b :=
  Finset.sum_comm

private lemma sum_pi_bool_prod {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → Bool → R) :
    (∑ σ : Fin d → Bool, ∏ j : Fin d, f j (σ j)) = ∏ j : Fin d, ∑ b : Bool, f j b := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.prod_univ_succ]
    have heq : (∑ σ : Fin (d + 1) → Bool, ∏ j : Fin (d + 1), f j (σ j)) =
        ∑ p : Bool × (Fin d → Bool), f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j) := by
      refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (d + 1) ↦ Bool)).symm _ _ fun σ ↦ ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [heq, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only
    rw [← Finset.mul_sum, ih]

private lemma indicator_parity_sum_bool (R : Type*) [CommRing R] {d : ℕ} (n : Fin d → ℕ)
    (r : Fin d → ℕ) :
    (∑ σ : Fin d → Bool,
      ∏ j : Fin d,
        (if (d - 1 - j.1) % 2 = r j % 2 then (if σ j then (-1 : R) else 1) else 1) *
          (if σ j then (-1 : R) else 1) ^ (n j)) =
      if ∀ j : Fin d, n j % 2 = (d - 1 - j.1 + 1 + r j) % 2 then (2 : R) ^ d else 0 := by
  rw [sum_pi_bool_prod (fun j b ↦
    (if (d - 1 - j.1) % 2 = r j % 2 then (if b then (-1 : R) else 1) else 1) *
      (if b then (-1 : R) else 1) ^ (n j))]
  have hfactor : ∀ j : Fin d,
      (∑ b : Bool,
        (if (d - 1 - j.1) % 2 = r j % 2 then (if b then (-1 : R) else 1) else 1) *
          (if b then (-1 : R) else 1) ^ (n j)) =
      if n j % 2 = (d - 1 - j.1 + 1 + r j) % 2 then (2 : R) else 0 := by
    intro j
    rw [Fintype.sum_bool]
    have hpow : (-1 : R) ^ (n j) = if n j % 2 = 0 then 1 else -1 := by
      rcases Nat.even_or_odd (n j) with ⟨k, hk⟩ | ⟨k, hk⟩
      · simp [hk, ← two_mul, pow_mul]
      · simp [hk, pow_add, pow_mul]
    simp only [↓reduceIte, Bool.false_eq_true, one_pow, mul_one]
    rw [hpow]
    have h1 : (d - 1 - j.1) % 2 = 0 ∨ (d - 1 - j.1) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have h2 : r j % 2 = 0 ∨ r j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have h3 : n j % 2 = 0 ∨ n j % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    have h4 : (d - 1 - j.1 + 1 + r j) % 2 = ((d - 1 - j.1) % 2 + 1 + r j % 2) % 2 := by omega
    rw [h4]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
      simp [h1, h2, h3, one_add_one_eq_two]
  simp_rw [hfactor]
  split_ifs with hall
  · simp [hall]
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

private def descBoundedTupleCongr {M d1 d2 : ℕ} (h : d1 = d2) :
    DescBoundedTuple M d1 ≃ DescBoundedTuple M d2 where
  toFun n := ⟨fun j ↦ n.1 (Fin.cast h.symm j),
    fun _ _ hab ↦ n.2.1 hab,
    fun j ↦ n.2.2 (Fin.cast h.symm j)⟩
  invFun n := ⟨fun j ↦ n.1 (Fin.cast h j),
    fun _ _ hab ↦ n.2.1 hab,
    fun j ↦ n.2.2 (Fin.cast h j)⟩
  left_inv n := by ext j; simp
  right_inv n := by ext j; simp

private lemma isMultipleTParity_congr {d₁ d₂ : ℕ} (hlen : d₁ = d₂) (f : Fin d₁ → ℕ) :
    IsMultipleTParity f ↔ IsMultipleTParity (fun j : Fin d₂ ↦ f (Fin.cast hlen.symm j)) := by
  subst hlen; rfl

private lemma isMultipleSParity_congr {d₁ d₂ : ℕ} (hlen : d₁ = d₂) (f : Fin d₁ → ℕ) :
    IsMultipleSParity f ↔ IsMultipleSParity (fun j : Fin d₂ ↦ f (Fin.cast hlen.symm j)) := by
  subst hlen; rfl

private lemma sum_descBoundedTuple_invPow_congr {K : Type*} [Field K] {M d1 d2 : ℕ}
    (hlen : d1 = d2) (P : (Fin d1 → ℕ) → Prop) [DecidablePred P]
    (Q : (Fin d2 → ℕ) → Prop) [DecidablePred Q]
    (hPQ : ∀ n : DescBoundedTuple M d1, P n.1 ↔ Q (descBoundedTupleCongr hlen n).1)
    (e1 : Fin d1 → ℕ) (e2 : Fin d2 → ℕ)
    (he : ∀ j : Fin d1, e1 j = e2 (Fin.cast hlen j)) :
    (∑ n : DescBoundedTuple M d1 with P n.1, ∏ j : Fin d1, (((n.1 j : K) ^ e1 j)⁻¹)) =
      ∑ m : DescBoundedTuple M d2 with Q m.1, ∏ j : Fin d2, (((m.1 j : K) ^ e2 j)⁻¹) := by
  refine Finset.sum_bij (fun n _ ↦ descBoundedTupleCongr hlen n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    exact (hPQ n).mp hn
  · intro n₁ _ n₂ _ h
    exact (descBoundedTupleCongr hlen).injective h
  · intro m hm
    refine ⟨(descBoundedTupleCongr hlen).symm m, ?_,
      (descBoundedTupleCongr hlen).apply_symm_apply m⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
    rw [hPQ, (descBoundedTupleCongr hlen).apply_symm_apply]
    exact hm
  · intro n _
    dsimp only [descBoundedTupleCongr]
    rw [← Fintype.prod_equiv (finCongr hlen)]
    intro j
    simp [he j]

private lemma descTruncatedEulerSum_ofFn (K : Type*) [Field K] (M d : ℕ)
    (f : Fin d → SignedIndex) :
    descTruncatedEulerSum K M (List.ofFn f) =
      ∑ n : DescBoundedTuple M d,
        ∏ j : Fin d,
          ((signedIndexRingSign K (f j)) ^ (n.1 j)) / ((n.1 j : K) ^ ((f j).abs : ℕ)) := by
  rw [descTruncatedEulerSum_def]
  have hlen : (List.ofFn f).length = d := List.length_ofFn
  rw [← Fintype.sum_equiv (descBoundedTupleCongr hlen)]
  intro n
  rw [← Fintype.prod_equiv (finCongr hlen)]
  intro j
  have hcast : Fin.cast hlen.symm (Fin.cast hlen j) = j := Fin.ext rfl
  simp only [descBoundedTupleCongr, Equiv.coe_fn_mk, finCongr_apply, Fin.getElem_fin,
    List.getElem_ofFn, hcast]
  rfl

private lemma ratCast_one_div_natCast (R : Type*) [DivisionRing R] {d : ℕ} (hd : d ≠ 0) :
    (((1 / (d : ℚ)) : ℚ) : R) = (d : R)⁻¹ := by
  set q : ℚ := 1 / (d : ℚ)
  have hqd : (q.num : ℚ) * (d : ℚ) = (q.den : ℚ) := by
    have h1 : q * (d : ℚ) = 1 := one_div_mul_cancel (Nat.cast_ne_zero.mpr hd)
    rw [← Rat.num_div_den q, div_mul_eq_mul_div,
      div_eq_one_iff_eq (Nat.cast_ne_zero.mpr q.den_nz)] at h1
    exact h1
  have hqdZ : q.num * (d : ℤ) = (q.den : ℤ) := by exact_mod_cast hqd
  have hpos : 0 < q.num := by
    have hpos' : (0 : ℤ) < q.num * (d : ℤ) := by
      rw [hqdZ]; exact Int.natCast_pos.mpr (Nat.pos_of_ne_zero q.den_nz)
    exact pos_of_mul_pos_left hpos' (Int.natCast_nonneg d)
  have hdvd : q.num.natAbs ∣ q.den := by
    refine ⟨d, ?_⟩
    zify [Int.natAbs_of_nonneg hpos.le]
    exact hqdZ.symm
  have hnum1 : q.num.natAbs = 1 := Nat.Coprime.eq_one_of_dvd q.reduced hdvd
  have hnum : q.num = 1 := by omega
  have hden : q.den = d := by
    zify
    rw [← hqdZ, hnum, one_mul]
  rw [Rat.cast_def, hnum, hden, Int.cast_one, one_div]

/-- Sign-sum expansion of finite multiple $T$-values (Section 2, line 296):
$$T_{\mathcal{A}}(s_1, \dots, s_d) = \frac{1}{2^d} \sum_{\sigma_1,\dots,\sigma_d = \pm 1}
  \left(\prod_{2 \mid d - j} \sigma_j\right)
  \zeta_{\mathcal{A}}(\mathbf{s}; \boldsymbol{\sigma}).$$ -/
theorem finiteMultipleT_eq_sum_signs (s : List ℕ+) :
    finiteMultipleT (s.map PNat.val) =
      ((1 / (2 : ℚ) ^ s.length)) •
        ∑ σ : Fin s.length → Bool, tSignWeight σ • finiteEulerSum (signedListOfSigns s σ) := by
  rw [finiteMultipleT_def, Finset.smul_sum]
  simp only [finiteEulerSum_def, rat_smul_mkKanekoZagier, ← map_sum]
  refine mkKanekoZagier_eq_of_forall_odd_prime fun p hp2ne ↦ ?_
  simp only [Finset.sum_apply, descTruncatedMultipleT, signedListOfSigns, tSignWeight]
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp2ne ⊢
  simp_rw [descTruncatedEulerSum_ofFn (ZMod p)]
  simp only [Finset.mul_sum]
  conv_rhs =>
    rw [fintype_sum_comm (α := Fin s.length → Bool) (β := DescBoundedTuple p s.length)
      (γ := ZMod p)]
  have hrhs :
      (∑ b : DescBoundedTuple p s.length,
        ∑ a : Fin s.length → Bool,
          (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) *
            (((∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 0 then (if a j then -1 else 1) else 1 : ℚ) :
              ZMod p) *
            ∏ j : Fin s.length,
              ((signedIndexRingSign (ZMod p)
                (if a j then SignedIndex.neg s[j] else SignedIndex.pos s[j])) ^ b.1 j) /
                ((b.1 j : ZMod p) ^
                  ((if a j then SignedIndex.neg s[j] else SignedIndex.pos s[j]).abs : ℕ)))) =
      ∑ b : DescBoundedTuple p s.length,
        if IsMultipleTParity b.1 then
          ∏ j : Fin s.length, (((b.1 j : ZMod p) ^ (s[j] : ℕ))⁻¹)
        else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpull :
        (∑ σ : Fin s.length → Bool,
          (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) *
            (((∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 0 then (if σ j then -1 else 1) else 1 : ℚ) :
              ZMod p) *
            ∏ j : Fin s.length,
              ((signedIndexRingSign (ZMod p)
                (if σ j then SignedIndex.neg s[j] else SignedIndex.pos s[j])) ^ n.1 j) /
                ((n.1 j : ZMod p) ^
                  ((if σ j then SignedIndex.neg s[j] else SignedIndex.pos s[j]).abs : ℕ)))) =
        (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) *
          ((∑ σ : Fin s.length → Bool,
            ∏ j : Fin s.length,
              (if (s.length - 1 - j.1) % 2 = 0 then (if σ j then (-1 : ZMod p) else 1) else 1) *
                (if σ j then (-1 : ZMod p) else 1) ^ (n.1 j)) *
          ∏ j : Fin s.length, (((n.1 j : ZMod p) ^ (s[j] : ℕ))⁻¹)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hcast :
          ((∏ j : Fin s.length,
            if (s.length - 1 - j.1) % 2 = 0 then (if σ j then (-1 : ℚ) else 1) else 1 : ℚ) :
            ZMod p) =
          ∏ j : Fin s.length,
            if (s.length - 1 - j.1) % 2 = 0 then (if σ j then (-1 : ZMod p) else 1) else 1 := by
        have hq :
            (∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 0 then (if σ j then (-1 : ℚ) else 1) else 1) =
            ((∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 0 then (if σ j then (-1 : ℤ) else 1) else 1 : ℤ) :
              ℚ) := by
          rw [Int.cast_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hq, Rat.cast_intCast, Int.cast_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hcast, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases σ j <;> simp [signedIndexRingSign, div_eq_mul_inv]
    rw [hpull]
    have hind := indicator_parity_sum_bool (ZMod p) n.1 (fun _ ↦ 0)
    simp only [Nat.zero_mod, add_zero] at hind
    rw [hind]
    have hpar_iff : (∀ j : Fin s.length, n.1 j % 2 = (s.length - 1 - j.1 + 1) % 2) ↔
        IsMultipleTParity n.1 := by
      refine forall_congr' fun j ↦ ?_
      have hsub : s.length - j.1 = s.length - 1 - j.1 + 1 := by omega
      rw [hsub]
    split_ifs with h1 h2 h3
    · have h2inv : (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) * (2 : ZMod p) ^ s.length = 1 := by
        have hq : (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) =
            (((2 ^ s.length : ℕ) : ZMod p))⁻¹ := by
          have h2nat : (1 / (2 : ℚ) ^ s.length) = 1 / ((2 ^ s.length : ℕ) : ℚ) := by simp
          rw [h2nat, ratCast_one_div_natCast (ZMod p) (pow_ne_zero s.length (by norm_num))]
        rw [hq, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀]
        apply pow_ne_zero
        intro h20
        have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
        exact hp2ne (Nat.le_antisymm hle hp.two_le)
      rw [← mul_assoc, h2inv, one_mul]
    · exact absurd (hpar_iff.mp h1) h2
    · exact absurd (hpar_iff.mpr h3) h1
    · simp
  rw [hrhs, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  have hlen : (s.map PNat.val).length = s.length := by simp
  exact sum_descBoundedTuple_invPow_congr hlen _ _
    (fun n ↦ isMultipleTParity_congr hlen n.1) _ _ (fun j ↦ by simp)

/-- Sign-sum expansion of finite multiple $S$-values (Section 2, line 296):
$$S_{\mathcal{A}}(s_1, \dots, s_d) = \frac{1}{2^d} \sum_{\sigma_1,\dots,\sigma_d = \pm 1}
  \left(\prod_{2 \nmid d - j} \sigma_j\right)
  \zeta_{\mathcal{A}}(\mathbf{s}; \boldsymbol{\sigma}).$$ -/
theorem finiteMultipleS_eq_sum_signs (s : List ℕ+) :
    finiteMultipleS (s.map PNat.val) =
      ((1 / (2 : ℚ) ^ s.length)) •
        ∑ σ : Fin s.length → Bool, sSignWeight σ • finiteEulerSum (signedListOfSigns s σ) := by
  rw [finiteMultipleS_def, Finset.smul_sum]
  simp only [finiteEulerSum_def, rat_smul_mkKanekoZagier, ← map_sum]
  refine mkKanekoZagier_eq_of_forall_odd_prime fun p hp2ne ↦ ?_
  simp only [Finset.sum_apply, descTruncatedMultipleS, signedListOfSigns, sSignWeight]
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only at hp2ne ⊢
  simp_rw [descTruncatedEulerSum_ofFn (ZMod p)]
  simp only [Finset.mul_sum]
  conv_rhs =>
    rw [fintype_sum_comm (α := Fin s.length → Bool) (β := DescBoundedTuple p s.length)
      (γ := ZMod p)]
  have hrhs :
      (∑ b : DescBoundedTuple p s.length,
        ∑ a : Fin s.length → Bool,
          (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) *
            (((∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 1 then (if a j then -1 else 1) else 1 : ℚ) :
              ZMod p) *
            ∏ j : Fin s.length,
              ((signedIndexRingSign (ZMod p)
                (if a j then SignedIndex.neg s[j] else SignedIndex.pos s[j])) ^ b.1 j) /
                ((b.1 j : ZMod p) ^
                  ((if a j then SignedIndex.neg s[j] else SignedIndex.pos s[j]).abs : ℕ)))) =
      ∑ b : DescBoundedTuple p s.length,
        if IsMultipleSParity b.1 then
          ∏ j : Fin s.length, (((b.1 j : ZMod p) ^ (s[j] : ℕ))⁻¹)
        else 0 := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hpull :
        (∑ σ : Fin s.length → Bool,
          (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) *
            (((∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 1 then (if σ j then -1 else 1) else 1 : ℚ) :
              ZMod p) *
            ∏ j : Fin s.length,
              ((signedIndexRingSign (ZMod p)
                (if σ j then SignedIndex.neg s[j] else SignedIndex.pos s[j])) ^ n.1 j) /
                ((n.1 j : ZMod p) ^
                  ((if σ j then SignedIndex.neg s[j] else SignedIndex.pos s[j]).abs : ℕ)))) =
        (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) *
          ((∑ σ : Fin s.length → Bool,
            ∏ j : Fin s.length,
              (if (s.length - 1 - j.1) % 2 = 1 then (if σ j then (-1 : ZMod p) else 1) else 1) *
                (if σ j then (-1 : ZMod p) else 1) ^ (n.1 j)) *
          ∏ j : Fin s.length, (((n.1 j : ZMod p) ^ (s[j] : ℕ))⁻¹)) := by
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      have hcast :
          ((∏ j : Fin s.length,
            if (s.length - 1 - j.1) % 2 = 1 then (if σ j then (-1 : ℚ) else 1) else 1 : ℚ) :
            ZMod p) =
          ∏ j : Fin s.length,
            if (s.length - 1 - j.1) % 2 = 1 then (if σ j then (-1 : ZMod p) else 1) else 1 := by
        have hq :
            (∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 1 then (if σ j then (-1 : ℚ) else 1) else 1) =
            ((∏ j : Fin s.length,
              if (s.length - 1 - j.1) % 2 = 1 then (if σ j then (-1 : ℤ) else 1) else 1 : ℤ) :
              ℚ) := by
          rw [Int.cast_prod]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          split_ifs <;> simp
        rw [hq, Rat.cast_intCast, Int.cast_prod]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      rw [hcast, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      cases σ j <;> simp [signedIndexRingSign, div_eq_mul_inv]
    rw [hpull]
    have hind := indicator_parity_sum_bool (ZMod p) n.1 (fun _ ↦ 1)
    simp only [Nat.one_mod] at hind
    rw [hind]
    have hpar_iff : (∀ j : Fin s.length, n.1 j % 2 = (s.length - 1 - j.1 + 1 + 1) % 2) ↔
        IsMultipleSParity n.1 := by
      refine forall_congr' fun j ↦ ?_
      have hsub : s.length - 1 - j.1 + 1 + 1 = (s.length - j.1 - 1) + 2 := by omega
      rw [hsub, Nat.add_mod_right]
    split_ifs with h1 h2 h3
    · have h2inv : (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) * (2 : ZMod p) ^ s.length = 1 := by
        have hq : (((1 / (2 : ℚ) ^ s.length) : ℚ) : ZMod p) =
            (((2 ^ s.length : ℕ) : ZMod p))⁻¹ := by
          have h2nat : (1 / (2 : ℚ) ^ s.length) = 1 / ((2 ^ s.length : ℕ) : ℚ) := by simp
          rw [h2nat, ratCast_one_div_natCast (ZMod p) (pow_ne_zero s.length (by norm_num))]
        rw [hq, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀]
        apply pow_ne_zero
        intro h20
        have hp2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
        have hle : p ≤ 2 := Nat.le_of_dvd (by norm_num) hp2
        exact hp2ne (Nat.le_antisymm hle hp.two_le)
      rw [← mul_assoc, h2inv, one_mul]
    · exact absurd (hpar_iff.mp h1) h2
    · exact absurd (hpar_iff.mpr h3) h1
    · simp
  rw [hrhs, Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero]
  have hlen : (s.map PNat.val).length = s.length := by simp
  exact sum_descBoundedTuple_invPow_congr hlen _ _
    (fun n ↦ isMultipleSParity_congr hlen n.1) _ _ (fun j ↦ by simp)

end FiniteSums

/-! ### Section 3: Alternating Multiple $T$- and $S$-Values -/

section AlternatingMTVs

/-- Primewise truncated alternating multiple $T$-value
$T_p(\mathbf{s}; \boldsymbol{\sigma}) =
  \sum_{\substack{p > n_1 > \dots > n_d > 0 \\ n_j \equiv d-j+1 \pmod 2}}
    \prod_{j=1}^d \frac{\sigma_j^{(n_j - d + j - 1)/2}}{n_j^{s_j}} \in K$. -/
noncomputable def descTruncatedAltT (K : Type*) [Field K] (M : ℕ) (s : List SignedIndex) : K :=
  ∑ n : DescBoundedTuple M s.length with IsMultipleTParity n.1,
    ∏ j : Fin s.length,
      ((signedIndexRingSign K s[j]) ^ ((n.1 j - (s.length - j.1)) / 2)) /
        ((n.1 j : K) ^ (s[j].abs : ℕ))

lemma descTruncatedAltT_def (K : Type*) [Field K] (M : ℕ) (s : List SignedIndex) :
    descTruncatedAltT K M s =
      ∑ n : DescBoundedTuple M s.length with IsMultipleTParity n.1,
        ∏ j : Fin s.length,
          ((signedIndexRingSign K s[j]) ^ ((n.1 j - (s.length - j.1)) / 2)) /
            ((n.1 j : K) ^ (s[j].abs : ℕ)) := rfl

/-- Primewise truncated alternating multiple $S$-value
$S_p(\mathbf{s}; \boldsymbol{\sigma}) =
  \sum_{\substack{p > n_1 > \dots > n_d > 0 \\ n_j \equiv d-j \pmod 2}}
    \prod_{j=1}^d \frac{\sigma_j^{(n_j - d + j)/2}}{n_j^{s_j}} \in K$. -/
noncomputable def descTruncatedAltS (K : Type*) [Field K] (M : ℕ) (s : List SignedIndex) : K :=
  ∑ n : DescBoundedTuple M s.length with IsMultipleSParity n.1,
    ∏ j : Fin s.length,
      ((signedIndexRingSign K s[j]) ^ ((n.1 j - (s.length - j.1 - 1)) / 2)) /
        ((n.1 j : K) ^ (s[j].abs : ℕ))

lemma descTruncatedAltS_def (K : Type*) [Field K] (M : ℕ) (s : List SignedIndex) :
    descTruncatedAltS K M s =
      ∑ n : DescBoundedTuple M s.length with IsMultipleSParity n.1,
        ∏ j : Fin s.length,
          ((signedIndexRingSign K s[j]) ^ ((n.1 j - (s.length - j.1 - 1)) / 2)) /
            ((n.1 j : K) ^ (s[j].abs : ℕ)) := rfl

/-- Finite alternating multiple $T$-value $T_{\mathcal{A}}(\mathbf{s}; \boldsymbol{\sigma})
\in \mathcal{A}$ (`Section 3`, line 378 / `Section 4`, line 939). -/
noncomputable def finiteAltMultipleT (s : List SignedIndex) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    descTruncatedAltT (ZMod p.1) p.1 s

/-- Finite alternating multiple $S$-value $S_{\mathcal{A}}(\mathbf{s}; \boldsymbol{\sigma})
\in \mathcal{A}$. -/
noncomputable def finiteAltMultipleS (s : List SignedIndex) : KanekoZagierRing :=
  mkKanekoZagier fun p ↦
    let : Fact p.1.Prime := ⟨p.2⟩
    descTruncatedAltS (ZMod p.1) p.1 s

lemma finiteAltMultipleT_def (s : List SignedIndex) :
    finiteAltMultipleT s = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      descTruncatedAltT (ZMod p.1) p.1 s := rfl

lemma finiteAltMultipleS_def (s : List SignedIndex) :
    finiteAltMultipleS s = mkKanekoZagier fun p ↦
      let : Fact p.1.Prime := ⟨p.2⟩
      descTruncatedAltS (ZMod p.1) p.1 s := rfl

@[simp, grind =]
theorem finiteAltMultipleT_nil : finiteAltMultipleT [] = 1 := by
  rw [finiteAltMultipleT_def]
  have h1 : (1 : KanekoZagierRing) = mkKanekoZagier 1 := rfl
  rw [h1]
  congr 1; funext p
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  have hcard : Fintype.card (DescBoundedTuple p 0) = 1 := by
    rw [← Fintype.card_congr (descBoundedTupleEquiv p 0)]
    simp
  simp [descTruncatedAltT, IsMultipleTParity, hcard]
  rfl

@[simp, grind =]
theorem finiteAltMultipleT_map_pos (s : List ℕ+) :
    finiteAltMultipleT (s.map SignedIndex.pos) = finiteMultipleT (s.map PNat.val) := by
  rw [finiteAltMultipleT_def, finiteMultipleT_def]
  congr 1; funext p
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  simp only [descTruncatedAltT, descTruncatedMultipleT, Fin.getElem_fin, List.getElem_map,
    signedIndexRingSign, SignedIndex.pos_abs, one_pow, one_div]
  have hlen : (s.map SignedIndex.pos).length = (s.map PNat.val).length := by simp
  exact sum_descBoundedTuple_invPow_congr hlen _ _
    (fun n ↦ isMultipleTParity_congr hlen n.1) _ _ (fun j ↦ by simp)

@[simp, grind =]
theorem finiteAltMultipleS_map_pos (s : List ℕ+) :
    finiteAltMultipleS (s.map SignedIndex.pos) = finiteMultipleS (s.map PNat.val) := by
  rw [finiteAltMultipleS_def, finiteMultipleS_def]
  congr 1; funext p
  rcases p with ⟨p, hp⟩
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  simp only [descTruncatedAltS, descTruncatedMultipleS, Fin.getElem_fin, List.getElem_map,
    signedIndexRingSign, SignedIndex.pos_abs, one_pow, one_div]
  have hlen : (s.map SignedIndex.pos).length = (s.map PNat.val).length := by simp
  exact sum_descBoundedTuple_invPow_congr hlen _ _
    (fun n ↦ isMultipleSParity_congr hlen n.1) _ _ (fun j ↦ by simp)

/-- Infinite alternating multiple $T$-value
$T(\mathbf{s}; \boldsymbol{\sigma}) = \lim_{M \to \infty} T_M(\mathbf{s}; \boldsymbol{\sigma})
= \lim_{M \to \infty} \sum_{\substack{M > n_1 > \dots > n_d > 0 \\
  n_j \equiv d-j+1 \pmod 2}} \prod_{j=1}^d \frac{\sigma_j^{(n_j - d + j - 1)/2}}{n_j^{s_j}}
\in \mathbb{R}$ (`Section 3`, line 380 / line 470). -/
noncomputable def altMultipleT (s : List SignedIndex) : ℝ :=
  Filter.limUnder Filter.atTop (fun M ↦ descTruncatedAltT ℝ M s)

lemma altMultipleT_def (s : List SignedIndex) :
    altMultipleT s = Filter.limUnder Filter.atTop (fun M ↦ descTruncatedAltT ℝ M s) := rfl

/-- At the empty index tuple, `altMultipleT [] = 1`. -/
@[simp, grind =]
theorem altMultipleT_nil : altMultipleT [] = 1 := by
  have hconst : ∀ M : ℕ, descTruncatedAltT ℝ M [] = 1 := fun M ↦ by
    have hcard : Fintype.card (DescBoundedTuple M 0) = 1 := by
      rw [← Fintype.card_congr (descBoundedTupleEquiv M 0)]
      simp
    simp [descTruncatedAltT, IsMultipleTParity, hcard]
  rw [altMultipleT_def]
  simp_rw [hconst]
  exact tendsto_const_nhds.limUnder_eq

/-- Leibniz evaluation
$T(\overline{1}) = \sum_{k=0}^\infty \frac{(-1)^k}{2k+1} = \frac{\pi}{4}$
for the conditionally convergent alternating multiple $T$-value at `[.neg 1]`. -/
theorem altMultipleT_singleton_neg_one : altMultipleT [.neg 1] = Real.pi / 4 := by
  have hM : ∀ M : ℕ, descTruncatedAltT ℝ M [.neg 1] =
      ∑ i ∈ Finset.range (M / 2), (-1 : ℝ) ^ i / (2 * (i : ℝ) + 1) := by
    intro M
    rw [descTruncatedAltT_def]
    symm
    refine Finset.sum_bij (fun i hi ↦ ⟨fun _ ↦ 2 * i + 1,
      fun a b hab ↦ by exfalso; have := a.isLt; have := b.isLt; simp at *; omega,
      fun _ ↦ ⟨Nat.succ_pos _, by dsimp only; rw [Finset.mem_range] at hi; omega⟩⟩)
      ?_ ?_ ?_ ?_
    · intro i _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun j ↦ ?_⟩
      fin_cases j
      simp
    · intro i₁ _ i₂ _ h
      have hi := congrFun (Subtype.mk.inj h) 0
      omega
    · intro n hn
      rw [Finset.mem_filter] at hn
      have hpar := hn.2 0
      simp only [List.length_singleton, Fin.val_zero, tsub_zero] at hpar
      have hlt := (n.2.2 0).2
      refine ⟨n.1 0 / 2, Finset.mem_range.mpr (by omega), Subtype.ext (funext fun j ↦ ?_)⟩
      fin_cases j
      change 2 * (n.1 0 / 2) + 1 = n.1 0
      omega
    · intro i _
      simp [signedIndexRingSign]
  have hdiv : Filter.Tendsto (fun M : ℕ ↦ M / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  rw [altMultipleT_def]
  simp_rw [hM]
  exact (Real.tendsto_sum_pi_div_four.comp hdiv).limUnder_eq

/-- Series representation of `altMultipleT` when $|s_1| \ge 2$ (so the series converges
absolutely). -/
theorem altMultipleT_eq_tsum {s : List SignedIndex}
    (hhead : ∀ hne : s ≠ [], 2 ≤ (s.head hne).abs) :
    altMultipleT s =
      ∑' n : {n : Fin s.length → ℕ // StrictAnti n ∧ (∀ j : Fin s.length, 0 < n j) ∧
          IsMultipleTParity n},
        ∏ j : Fin s.length,
          ((signedIndexRingSign ℝ s[j]) ^ ((n.1 j - (s.length - j.1)) / 2)) /
            ((n.1 j : ℝ) ^ (s[j].abs : ℕ)) := by
  let T := {n : Fin s.length → ℕ // StrictAnti n ∧ (∀ j : Fin s.length, 0 < n j) ∧
    IsMultipleTParity n}
  let term : T → ℝ := fun n ↦ ∏ j : Fin s.length,
    ((signedIndexRingSign ℝ s[j]) ^ ((n.1 j - (s.length - j.1)) / 2)) /
      ((n.1 j : ℝ) ^ (s[j].abs : ℕ))
  let φ : T → {k : Fin s.length → ℕ // StrictAnti k} := fun n ↦
    ⟨fun j ↦ n.1 j - 1, fun i j hij ↦ Nat.sub_lt_sub_right (n.2.2.1 j) (n.2.1 hij)⟩
  have hφ_inj : Function.Injective φ := fun n₁ n₂ h ↦ Subtype.ext (funext fun j ↦ by
    have h1 := n₁.2.2.1 j; have h2 := n₂.2.2.1 j
    have hj := congrFun (Subtype.mk.inj h) j; omega)
  have hnorm : ∀ n : T, ‖term n‖ = ‖eulerSumTerm s (φ n)‖ := fun n ↦ by
    rw [eulerSumTerm_def]
    simp only [term, norm_prod, norm_div, norm_pow, Real.norm_eq_abs]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsgn : |signedIndexRingSign ℝ s[j]| = 1 := by
      cases s[j] <;> simp [signedIndexRingSign]
    have hadd : ((φ n).1 j + 1 : ℝ) = (n.1 j : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (n.2.2.1 j)
    rw [hsgn, SignedIndex.abs_sgn, one_pow, one_pow, hadd]
  have hsumm : Summable term := Summable.of_norm <|
    ((summable_norm_eulerSumTerm hhead).comp_injective hφ_inj).congr fun n ↦ (hnorm n).symm
  let emb : ∀ M : ℕ, {n : DescBoundedTuple M s.length // IsMultipleTParity n.1} ↪ T :=
    fun M ↦ ⟨fun n ↦ ⟨n.1.1, n.1.2.1, fun j ↦ (n.1.2.2 j).1, n.2⟩,
      fun a b h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))⟩
  have hS : Filter.Tendsto (fun M : ℕ ↦ Finset.univ.map (emb M)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro F
    refine Filter.eventually_atTop.mpr
      ⟨F.sup (fun n ↦ Finset.univ.sup (fun j ↦ n.1 j + 1)), fun M hM n hn ↦ ?_⟩
    have hlt : ∀ j : Fin s.length, n.1 j < M := fun j ↦ by
      have h1 : n.1 j + 1 ≤ Finset.univ.sup (fun i ↦ n.1 i + 1) :=
        Finset.le_sup (f := fun i ↦ n.1 i + 1) (Finset.mem_univ j)
      have h2 : Finset.univ.sup (fun i ↦ n.1 i + 1) ≤
          F.sup (fun w ↦ Finset.univ.sup (fun i ↦ w.1 i + 1)) :=
        Finset.le_sup (f := fun w ↦ Finset.univ.sup (fun i ↦ w.1 i + 1)) hn
      omega
    exact Finset.mem_map.mpr
      ⟨⟨⟨n.1, n.2.1, fun j ↦ ⟨n.2.2.1 j, hlt j⟩⟩, n.2.2.2⟩, Finset.mem_univ _, rfl⟩
  have htend : Filter.Tendsto (fun M ↦ descTruncatedAltT ℝ M s) Filter.atTop
      (nhds (∑' n : T, term n)) := by
    refine (hsumm.hasSum.comp hS).congr fun M ↦ ?_
    dsimp only [Function.comp_def]
    rw [Finset.sum_map, descTruncatedAltT_def]
    symm
    exact Finset.sum_subtype (Finset.univ.filter fun n : DescBoundedTuple M s.length ↦
      IsMultipleTParity n.1) (fun _ ↦ by simp) _
  rw [altMultipleT_def]
  exact htend.limUnder_eq

end AlternatingMTVs

/-! ### Section 4: Three-Letter Word Algebra, Conversions $\mathbf{p}, \mathbf{q}$, $\tau$,
and Shuffle -/

section WordAlgebra

/-- Three-letter alphabet $\{\mathtt{y}_0, \mathtt{y}_1, \mathtt{y}_{-1}\}$ (also identified with
$\{\mathtt{x}_0, \mathtt{x}_1, \mathtt{x}_{-1}\}$). -/
inductive Letter3 : Type
  /-- The letter $\mathtt{y}_0$ (or $\mathtt{x}_0$). -/
  | zero
  /-- The letter $\mathtt{y}_1$ (or $\mathtt{x}_1$). -/
  | pos
  /-- The letter $\mathtt{y}_{-1}$ (or $\mathtt{x}_{-1}$). -/
  | neg
  deriving DecidableEq, Repr

instance instFintypeLetter3 : Fintype Letter3 where
  elems := {.zero, .pos, .neg}
  complete a := by cases a <;> simp

instance instNontrivialLetter3 : Nontrivial Letter3 :=
  ⟨⟨.zero, .pos, nofun⟩⟩

/-- Words on $\{\mathtt{y}_0, \mathtt{y}_1, \mathtt{y}_{-1}\}$. -/
abbrev Word3 : Type := FreeMonoid Letter3

instance instDecidableEqWord3 : DecidableEq Word3 := fun u v ↦
  decidable_of_iff (u.toList = v.toList) FreeMonoid.toListEquiv.injective.eq_iff

/-- The noncommutative $\mathbb{Q}$-algebra of words $\mathfrak{T}_2^* = \mathfrak{A}_2^* =
\mathbb{Q}\langle \mathtt{y}_0, \mathtt{y}_1, \mathtt{y}_{-1} \rangle$. -/
abbrev WordAlg3 : Type := MonoidAlgebra ℚ Word3

/-- The letter $\mathtt{y}_1$ or $\mathtt{y}_{-1}$ for a sign $\sigma \in \{1, -1\}$. -/
def letterOfSign (σ : ℤ) : Letter3 :=
  if σ = -1 then .neg else .pos

lemma letterOfSign_def (σ : ℤ) :
    letterOfSign σ = if σ = -1 then .neg else .pos := rfl

/-- A word belongs to $\mathfrak{T}_2^1$ ($\mathfrak{A}_2^1$) iff it is empty or does not end with
$\mathtt{y}_0$. -/
def IsAdmissibleTailWord (w : Word3) : Prop :=
  w = 1 ∨ (w.toList.getLast? ≠ some .zero ∧ w.toList ≠ [])

lemma IsAdmissibleTailWord_def (w : Word3) :
    IsAdmissibleTailWord w ↔ w = 1 ∨ (w.toList.getLast? ≠ some .zero ∧ w.toList ≠ []) := Iff.rfl

/-- A word belongs to $\mathfrak{T}_1^1$ ($\mathfrak{A}_1^1$) iff it lies in $\mathfrak{T}_2^1$
and contains no letter $\mathtt{y}_{-1}$. -/
def IsUnsignedWord (w : Word3) : Prop :=
  IsAdmissibleTailWord w ∧ ∀ c ∈ w.toList, c ≠ .neg

lemma IsUnsignedWord_def (w : Word3) :
    IsUnsignedWord w ↔ IsAdmissibleTailWord w ∧ ∀ c ∈ w.toList, c ≠ .neg := Iff.rfl

/-- Depth of a word (number of non-zero letters $\mathtt{y}_1$ or $\mathtt{y}_{-1}$). -/
def wordDepth (w : Word3) : ℕ :=
  w.toList.countP (fun c ↦ c ≠ .zero)

lemma wordDepth_def (w : Word3) :
    wordDepth w = w.toList.countP (fun c ↦ c ≠ .zero) := rfl

/-- Weight of a word (total length of the word). -/
def wordWeight (w : Word3) : ℕ :=
  w.toList.length

lemma wordWeight_def (w : Word3) :
    wordWeight w = w.toList.length := rfl

/-- Block word $\mathtt{y}_0^{s-1} \mathtt{y}_\sigma$ corresponding to a single signed index. -/
def blockWordOfSigned : SignedIndex → Word3
  | .pos a => FreeMonoid.ofList (List.replicate (a.1 - 1) .zero ++ [.pos])
  | .neg a => FreeMonoid.ofList (List.replicate (a.1 - 1) .zero ++ [.neg])

lemma blockWordOfSigned_def (x : SignedIndex) :
    blockWordOfSigned x = match x with
      | .pos a => FreeMonoid.ofList (List.replicate (a.1 - 1) .zero ++ [.pos])
      | .neg a => FreeMonoid.ofList (List.replicate (a.1 - 1) .zero ++ [.neg]) := rfl

/-- Word $\mathtt{y}_0^{s_1-1}\mathtt{y}_{\sigma_1} \cdots \mathtt{y}_0^{s_d-1}\mathtt{y}_{\sigma_d}
\in \mathfrak{T}_2^1$ associated to a list of signed indices. -/
def wordOfSignedList (s : List SignedIndex) : Word3 :=
  FreeMonoid.ofList ((s.map fun x ↦ match x with
    | .pos a => List.replicate (a.1 - 1) .zero ++ [.pos]
    | .neg a => List.replicate (a.1 - 1) .zero ++ [.neg]).flatten)

lemma wordOfSignedList_def (s : List SignedIndex) :
    wordOfSignedList s = FreeMonoid.ofList ((s.map fun x ↦ match x with
      | .pos a => List.replicate (a.1 - 1) .zero ++ [.pos]
      | .neg a => List.replicate (a.1 - 1) .zero ++ [.neg]).flatten) := rfl

/-- Helper accumulating leading zeros when decoding a `List Letter3` into `List SignedIndex`. -/
def signedListOfLetterList : List Letter3 → ℕ → List SignedIndex
  | [], _ => []
  | .zero :: rest, k => signedListOfLetterList rest (k + 1)
  | .pos :: rest, k => .pos ⟨k + 1, Nat.succ_pos k⟩ :: signedListOfLetterList rest 0
  | .neg :: rest, k => .neg ⟨k + 1, Nat.succ_pos k⟩ :: signedListOfLetterList rest 0

lemma signedListOfLetterList_def (l : List Letter3) (k : ℕ) :
    signedListOfLetterList l k = match l with
      | [] => []
      | .zero :: rest => signedListOfLetterList rest (k + 1)
      | .pos :: rest => .pos ⟨k + 1, Nat.succ_pos k⟩ :: signedListOfLetterList rest 0
      | .neg :: rest => .neg ⟨k + 1, Nat.succ_pos k⟩ :: signedListOfLetterList rest 0 := by
  cases l with | nil => rfl | cons c rest => cases c <;> rfl

/-- Inverse map extracting a list of signed indices from a word in $\mathfrak{T}_2^1$. -/
def signedListOfWord (w : Word3) : List SignedIndex :=
  signedListOfLetterList w.toList 0

lemma signedListOfWord_def (w : Word3) :
    signedListOfWord w = signedListOfLetterList w.toList 0 := rfl

private lemma signedListOfLetterList_replicate_zero (m k : ℕ) (rest : List Letter3) :
    signedListOfLetterList (List.replicate m .zero ++ rest) k =
      signedListOfLetterList rest (k + m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, signedListOfLetterList, ih]
    congr 1; omega

/-- `signedListOfWord` is a left inverse to `wordOfSignedList` on all `List SignedIndex`. -/
@[simp, grind =]
theorem signedListOfWord_wordOfSignedList (s : List SignedIndex) :
    signedListOfWord (wordOfSignedList s) = s := by
  rw [signedListOfWord, wordOfSignedList, FreeMonoid.toList_ofList]
  induction s with
  | nil => rfl
  | cons x rest ih =>
    cases x with
    | pos a =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc,
        signedListOfLetterList_replicate_zero, zero_add, List.singleton_append,
        signedListOfLetterList, ih]
      congr 2; exact Subtype.ext (Nat.sub_add_cancel a.pos)
    | neg a =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc,
        signedListOfLetterList_replicate_zero, zero_add, List.singleton_append,
        signedListOfLetterList, ih]
      congr 2; exact Subtype.ext (Nat.sub_add_cancel a.pos)

/-- Series-to-integral conversion $\mathbf{p} : \mathfrak{T}_2^1 \to \mathfrak{T}_2^1$
(`\eqref{equ:bfp}`), replacing $\sigma_j$ by $\eta_j = \sigma_1 \cdots \sigma_j$. -/
def wordToIntegral (w : Word3) : Word3 :=
  let s := signedListOfWord w
  wordOfSignedList (List.ofFn fun j : Fin s.length ↦
    let η : ℤ := (List.range (j.1 + 1)).foldl
      (fun acc i ↦ if hi : i < s.length then
        acc * (match s[i] with | .pos _ => 1 | .neg _ => -1) else acc) 1
    let a : ℕ+ := match s[j] with | .pos x => x | .neg x => x
    if η = -1 then .neg a else .pos a)

lemma wordToIntegral_def (w : Word3) :
    wordToIntegral w =
      let s := signedListOfWord w
      wordOfSignedList (List.ofFn fun j : Fin s.length ↦
        let η : ℤ := (List.range (j.1 + 1)).foldl
          (fun acc i ↦ if hi : i < s.length then
            acc * (match s[i] with | .pos _ => 1 | .neg _ => -1) else acc) 1
        let a : ℕ+ := match s[j] with | .pos x => x | .neg x => x
        if η = -1 then .neg a else .pos a) := rfl

/-- Integral-to-series conversion $\mathbf{q} : \mathfrak{T}_2^1 \to \mathfrak{T}_2^1$
(`\eqref{equ:bfq}`), replacing $\eta_j$ by $\sigma_j = \eta_j / \eta_{j-1}$. -/
def wordToSeries (w : Word3) : Word3 :=
  let s := signedListOfWord w
  wordOfSignedList (List.ofFn fun j : Fin s.length ↦
    let sgnJ : ℤ := match s[j] with | .pos _ => 1 | .neg _ => -1
    let σ : ℤ := if hj : 0 < j.1 then
      sgnJ * (match s[j.1 - 1] with | .pos _ => 1 | .neg _ => -1)
    else sgnJ
    let a : ℕ+ := match s[j] with | .pos x => x | .neg x => x
    if σ = -1 then .neg a else .pos a)

lemma wordToSeries_def (w : Word3) :
    wordToSeries w =
      let s := signedListOfWord w
      wordOfSignedList (List.ofFn fun j : Fin s.length ↦
        let sgnJ : ℤ := match s[j] with | .pos _ => 1 | .neg _ => -1
        let σ : ℤ := if hj : 0 < j.1 then
          sgnJ * (match s[j.1 - 1] with | .pos _ => 1 | .neg _ => -1)
        else sgnJ
        let a : ℕ+ := match s[j] with | .pos x => x | .neg x => x
        if σ = -1 then .neg a else .pos a) := rfl

/-- Word-level shuffle product on `List Letter3`. -/
def listShuffle3 : List Letter3 → List Letter3 → List (List Letter3)
  | [], v => [v]
  | u, [] => [u]
  | a :: u, b :: v =>
      (listShuffle3 u (b :: v)).map (a :: ·) ++ (listShuffle3 (a :: u) v).map (b :: ·)

lemma listShuffle3_def (u v : List Letter3) :
    listShuffle3 u v = match u, v with
      | [], v => [v]
      | u, [] => [u]
      | a :: u, b :: v =>
          (listShuffle3 u (b :: v)).map (a :: ·) ++ (listShuffle3 (a :: u) v).map (b :: ·) := by
  rcases u with _ | ⟨a, u⟩ <;> rcases v with _ | ⟨b, v⟩ <;> simp [listShuffle3]

/-- Word-level shuffle product on `Word3`. -/
def wordShuffle3 (u v : Word3) : List Word3 :=
  (listShuffle3 u.toList v.toList).map FreeMonoid.ofList

lemma wordShuffle3_def (u v : Word3) :
    wordShuffle3 u v = (listShuffle3 u.toList v.toList).map FreeMonoid.ofList := rfl

/-- $\mathbb{Q}$-bilinear shuffle product $\shuffle$ on `WordAlg3`. -/
noncomputable def algShuffle3 (f g : WordAlg3) : WordAlg3 :=
  (MonoidAlgebra.coeffAddEquiv f).sum fun u cu ↦
    (MonoidAlgebra.coeffAddEquiv g).sum fun v cv ↦
      ((wordShuffle3 u v).map fun w ↦ MonoidAlgebra.single w (cu * cv)).sum

lemma algShuffle3_def (f g : WordAlg3) :
    algShuffle3 f g =
      (MonoidAlgebra.coeffAddEquiv f).sum fun u cu ↦
        (MonoidAlgebra.coeffAddEquiv g).sum fun v cv ↦
          ((wordShuffle3 u v).map fun w ↦ MonoidAlgebra.single w (cu * cv)).sum := rfl

/-- Word-level reversal involution $\tau$ on $\mathfrak{T}_1^1$ (`Section 3`, line 476):
$\tau(\mathtt{y}_0^{s_1-1}\mathtt{y}_1 \cdots \mathtt{y}_0^{s_d-1}\mathtt{y}_1) =
  (-1)^{s_1+\dots+s_d} \mathtt{y}_0^{s_d-1}\mathtt{y}_1 \cdots \mathtt{y}_0^{s_1-1}\mathtt{y}_1$. -/
noncomputable def tauRevWord (w : Word3) : WordAlg3 :=
  let s := signedListOfWord w
  MonoidAlgebra.single (wordOfSignedList s.reverse) ((-1 : ℚ) ^ (SignedIndex.weight s))

lemma tauRevWord_def (w : Word3) :
    tauRevWord w =
      let s := signedListOfWord w
      MonoidAlgebra.single (wordOfSignedList s.reverse) ((-1 : ℚ) ^ (SignedIndex.weight s)) := rfl

/-- $\mathbb{Q}$-linear extension of $\tau$ to `WordAlg3`. -/
noncomputable def tauRev (f : WordAlg3) : WordAlg3 :=
  (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • tauRevWord w

lemma tauRev_def (f : WordAlg3) :
    tauRev f = (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • tauRevWord w := rfl

/-- Word-level finite Euler sum $\zeta_{\mathcal{A}}(\mathbf{w})$ (`Section 3`, line 436). -/
noncomputable def finiteEulerSumWord (w : Word3) : KanekoZagierRing :=
  finiteEulerSum (signedListOfWord (wordToSeries w))

lemma finiteEulerSumWord_def (w : Word3) :
    finiteEulerSumWord w = finiteEulerSum (signedListOfWord (wordToSeries w)) := rfl

/-- $\mathbb{Q}$-linear extension of $\zeta_{\mathcal{A}}$ to `WordAlg3`. -/
noncomputable def finiteEulerSumLin (f : WordAlg3) : KanekoZagierRing :=
  (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • finiteEulerSumWord w

lemma finiteEulerSumLin_def (f : WordAlg3) :
    finiteEulerSumLin f = (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • finiteEulerSumWord w :=
  rfl

/-- Word-level finite alternating multiple $T$-value
$T_{\mathcal{A}}(\mathbf{w}) := T_{\mathcal{A}, \shuffle}(\mathbf{w}) =
  T_{\mathcal{A}, *}(\mathbf{q}(\mathbf{w}))$ (`Section 3`, line 474). -/
noncomputable def finiteAltMultipleTWord (w : Word3) : KanekoZagierRing :=
  finiteAltMultipleT (signedListOfWord (wordToSeries w))

lemma finiteAltMultipleTWord_def (w : Word3) :
    finiteAltMultipleTWord w = finiteAltMultipleT (signedListOfWord (wordToSeries w)) := rfl

/-- $\mathbb{Q}$-linear extension of $T_{\mathcal{A}}$ to `WordAlg3`. -/
noncomputable def finiteAltMultipleTLin (f : WordAlg3) : KanekoZagierRing :=
  (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • finiteAltMultipleTWord w

lemma finiteAltMultipleTLin_def (f : WordAlg3) :
    finiteAltMultipleTLin f =
      (MonoidAlgebra.coeffAddEquiv f).sum fun w c ↦ c • finiteAltMultipleTWord w := rfl

end WordAlgebra

/-! ### Section 5: Weight Subspaces $\mathsf{FES}_w$, $\mathsf{ES}_w$, $\mathsf{FMTV}_w$,
$\mathsf{FAMTV}_w$ -/

section WeightSubspaces

/-- $\mathsf{FES}_w$: the $\mathbb{Q}$-subspace of $\mathcal{A}$ spanned by all finite Euler sums
$\zeta_{\mathcal{A}}(\mathbf{s})$ of weight $|\mathbf{s}| = w$. -/
noncomputable def fesSubspace (w : ℕ) : Submodule ℚ KanekoZagierRing :=
  Submodule.span ℚ {x : KanekoZagierRing |
    ∃ s : List SignedIndex, SignedIndex.weight s = w ∧ finiteEulerSum s = x}

lemma fesSubspace_def (w : ℕ) :
    fesSubspace w = Submodule.span ℚ {x : KanekoZagierRing |
      ∃ s : List SignedIndex, SignedIndex.weight s = w ∧ finiteEulerSum s = x} := rfl

/-- $\mathsf{ES}_w$: the $\mathbb{Q}$-subspace of $\mathbb{R}$ spanned by all admissible Euler sums
$\zeta(\mathbf{s})$ of weight $|\mathbf{s}| = w$. -/
noncomputable def esSubspace (w : ℕ) : Submodule ℚ ℝ :=
  Submodule.span ℚ {x : ℝ |
    ∃ s : List SignedIndex, SignedIndex.weight s = w ∧
      (∀ hne : s ≠ [], s.head hne ≠ .pos 1) ∧ eulerSum s = x}

lemma esSubspace_def (w : ℕ) :
    esSubspace w = Submodule.span ℚ {x : ℝ |
      ∃ s : List SignedIndex, SignedIndex.weight s = w ∧
        (∀ hne : s ≠ [], s.head hne ≠ .pos 1) ∧ eulerSum s = x} := rfl

/-- $\mathsf{FMTV}_w$: the $\mathbb{Q}$-subspace of $\mathcal{A}$ spanned by all finite multiple
$T$-values $T_{\mathcal{A}}(\mathbf{s})$ of weight $|\mathbf{s}| = w$. -/
noncomputable def fmtvSubspace (w : ℕ) : Submodule ℚ KanekoZagierRing :=
  Submodule.span ℚ {x : KanekoZagierRing |
    ∃ s : List ℕ+, (s.map PNat.val).sum = w ∧ finiteMultipleT (s.map PNat.val) = x}

lemma fmtvSubspace_def (w : ℕ) :
    fmtvSubspace w = Submodule.span ℚ {x : KanekoZagierRing |
      ∃ s : List ℕ+, (s.map PNat.val).sum = w ∧ finiteMultipleT (s.map PNat.val) = x} := rfl

/-- $\mathsf{FAMTV}_w$: the $\mathbb{Q}$-subspace of $\mathcal{A}$ spanned by all finite alternating
multiple $T$-values $T_{\mathcal{A}}(\mathbf{s})$ of weight $|\mathbf{s}| = w$. -/
noncomputable def famtvSubspace (w : ℕ) : Submodule ℚ KanekoZagierRing :=
  Submodule.span ℚ {x : KanekoZagierRing |
    ∃ s : List SignedIndex, SignedIndex.weight s = w ∧ finiteAltMultipleT s = x}

lemma famtvSubspace_def (w : ℕ) :
    famtvSubspace w = Submodule.span ℚ {x : KanekoZagierRing |
      ∃ s : List SignedIndex, SignedIndex.weight s = w ∧ finiteAltMultipleT s = x} := rfl

end WeightSubspaces

end Papers.arxiv_2403_18075
