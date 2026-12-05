module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami and Themba Dube, "Revisiting Baer elements", arXiv:2405.11665 (v1),
https://arxiv.org/abs/2405.11665v1 (published in Int. Electron. J. Algebra, 37 (2025), pp. 201-219).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.Nucleus
public import Papers.arxiv_2405_11665.BaerElements

/-!
# Baer Closures, Nuclei, and Distinguished Baer Elements (`arXiv:2405.11665`, Section 4)

This module formalizes Section 4 of Amartya Goswami and Themba Dube, *Revisiting Baer elements*
(`arXiv:2405.11665`): the Baer closure operator $\mathfrak{c}$, its fundamental algebraic and
radical properties, equivalent conditions for closedness of Baer elements under joins, the
nucleus / quantic-nucleus / localic-nucleus perspectives, the compact frame structure on
$\mathfrak{B}(L)$, the Niefield--Rosenthal factorization for surjective complete multiplicative
lattice homomorphisms, and characterizations of maximal, prime, semiprime, and meet-irreducible
Baer elements.

## Main declarations

- `Papers.arxiv_2405_11665.baerClosure`: the Baer closure
  $\mathfrak{c}(a) := \bigwedge \{x \in \mathfrak{B}(L) \mid a \le x\}$ (`\label{dbl}`).
- `Papers.arxiv_2405_11665.baerClosure_isLeast_isBaer`,
  `Papers.arxiv_2405_11665.baerClosure_eq_self_iff`,
  `Papers.arxiv_2405_11665.baerClosure_top`,
  `Papers.arxiv_2405_11665.forall_baerClosure_eq_top_iff_all_isMaximal_isBaer`,
  `Papers.arxiv_2405_11665.baerClosure_bot`,
  `Papers.arxiv_2405_11665.baerClosure_mono`,
  `Papers.arxiv_2405_11665.baerClosure_baerClosure`,
  `Papers.arxiv_2405_11665.radical_le_baerClosure`,
  `Papers.arxiv_2405_11665.baerClosure_radical`,
  `Papers.arxiv_2405_11665.baerClosure_pow`,
  `Papers.arxiv_2405_11665.sup_baerClosure_le_baerClosure_sup`,
  `Papers.arxiv_2405_11665.baerClosure_sup_baerClosure`,
  `Papers.arxiv_2405_11665.baerClosure_mul_eq_inf`,
  `Papers.arxiv_2405_11665.baerClosure_mul_of_isBMultiplicative`:
  Proposition `\label{lclk}` (1)--(12).
- `Papers.arxiv_2405_11665.baer_sup_tfae`: Proposition `\label{cujo}` (equivalent
  criteria for join-closedness of Baer elements).
- `Papers.arxiv_2405_11665.IsQuanticNucleus`,
  `Papers.arxiv_2405_11665.IsLaxQuanticNucleus`,
  `Papers.arxiv_2405_11665.IsSimmonsNucleus`,
  `Papers.arxiv_2405_11665.IsMultiplicativeNucleus`,
  `Papers.arxiv_2405_11665.isQuanticNucleus_baerClosure_of_isBMultiplicative`,
  `Papers.arxiv_2405_11665.baerNucleus`,
  `Papers.arxiv_2405_11665.isSimmonsNucleus_baerClosure`,
  `Papers.arxiv_2405_11665.isMultiplicativeNucleus_baerClosure_iff`,
  `Papers.arxiv_2405_11665.baerClosure_mul_baerClosure_right`,
  `Papers.arxiv_2405_11665.baerClosure_baerClosure_mul_left`,
  `Papers.arxiv_2405_11665.baerClosure_baerClosure_mul_baerClosure`:
  nucleus definitions and propositions (Section 4, lines 556--588).
- `Papers.arxiv_2405_11665.BaerElem`,
  `Papers.arxiv_2405_11665.baerClosureHom`,
  `Papers.arxiv_2405_11665.BaerElem.instOrderFrame`,
  `Papers.arxiv_2405_11665.BaerElem.isCompactElement_top`,
  `Papers.arxiv_2405_11665.LaxNucleusFixed`,
  `Papers.arxiv_2405_11665.surjective_completeMulLatticeHom_factorization`:
  multiplicative lattice and compact frame structures on $\mathfrak{B}(L)$ and the
  Niefield--Rosenthal factorization theorem (lines 589--603).
- `Papers.arxiv_2405_11665.maximal_isBaer_of_isMaximal`,
  `Papers.arxiv_2405_11665.isMaximal_iff_maximal_isBaer_of_baerClosure_eq_top`,
  `Papers.arxiv_2405_11665.isPrime_of_maximal_isBaer_proper`,
  `Papers.arxiv_2405_11665.isPrime_iff_baer_of_isBaer`,
  `Papers.arxiv_2405_11665.isSemiprime_iff_baer_of_isBaer`,
  `Papers.arxiv_2405_11665.isMeetIrreducible_iff_baer_of_isBaer`:
  maximal, prime, semiprime, and meet-irreducible Baer elements (lines 607--655).

## Source correspondence

All references are to `main.tex` (`arXiv:2405.11665`, Section 4,
`\label{bcl}`, lines 452--656):
- `\label{dbl}` (lines 456--459): `baerClosure`.
- `\label{lclk}` (lines 463--493): `baerClosure_isLeast_isBaer` (1),
  `baerClosure_eq_self_iff` (2), `baerClosure_top` and
  `forall_baerClosure_eq_top_iff_all_isMaximal_isBaer` (3), `baerClosure_bot` (4),
  `baerClosure_mono` (5), `baerClosure_baerClosure` (6), `radical_le_baerClosure` (7),
  `baerClosure_radical` (8), `baerClosure_pow` (9), `sup_baerClosure_le_baerClosure_sup` and
  `baerClosure_sup_baerClosure` (10), `baerClosure_mul_eq_inf` (11),
  `baerClosure_mul_of_isBMultiplicative` (12).
- `\label{cujo}` (lines 535--550): `baer_sup_tfae`.
- Quantic nucleus proposition (lines 556--567): `IsQuanticNucleus`,
  `isQuanticNucleus_baerClosure_of_isBMultiplicative`.
- Nucleus and multiplicative nucleus proposition (lines 569--580): `IsSimmonsNucleus`,
  `IsMultiplicativeNucleus`, `baerNucleus`, `isSimmonsNucleus_baerClosure`,
  `isMultiplicativeNucleus_baerClosure_iff`.
- Quantic nucleus identities (lines 584--588): `baerClosure_mul_baerClosure_right`,
  `baerClosure_baerClosure_mul_left`, `baerClosure_baerClosure_mul_baerClosure`.
- Multiplicative lattice & factorization theorem (lines 589--596): `BaerElem`, `baerClosureHom`,
  `LaxNucleusFixed`, `surjective_completeMulLatticeHom_factorization`.
- Compact frame theorem (lines 598--603): `BaerElem.instOrderFrame`,
  `BaerElem.isCompactElement_top`.
- Maximal Baer proposition & prime corollary (lines 607--623): `maximal_isBaer_of_isMaximal`,
  `isMaximal_iff_maximal_isBaer_of_baerClosure_eq_top`, `isPrime_of_maximal_isBaer_proper`.
- `\label{pebe}` (lines 627--643): `isPrime_iff_baer_of_isBaer`,
  `isPrime_iff_isProper_and_baer_of_isBaer`, `isSemiprime_iff_baer_of_isBaer`.
- Meet-irreducible proposition (lines 647--655): `isMeetIrreducible_iff_baer_of_isBaer`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11665

open MultiplicativeLattice

/-! ### Baer Closures and Basic Properties -/

section BaerClosureBasic

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- Definition `\label{dbl}`: the *Baer closure* of an element `a ∈ L` is the meet of all
Baer elements above `a`. -/
def baerClosure (a : L) : L :=
  sInf {x : L | IsBaer x ∧ a ≤ x}

/-- Unfolding equation for `baerClosure`. -/
lemma baerClosure_def (a : L) :
    baerClosure a = sInf {x : L | IsBaer x ∧ a ≤ x} := rfl

/-- Any element lies below its Baer closure. -/
lemma le_baerClosure (a : L) : a ≤ baerClosure a :=
  le_sInf fun _ h ↦ h.2

/-- The Baer closure of any element is a Baer element. -/
lemma isBaer_baerClosure (a : L) : IsBaer (baerClosure a) :=
  isBaer_sInf fun _ h ↦ h.1

/-- If `x` is a Baer element above `a`, then `baerClosure a ≤ x`. -/
lemma baerClosure_le_of_isBaer {a x : L} (hx : IsBaer x) (hax : a ≤ x) :
    baerClosure a ≤ x :=
  sInf_le ⟨hx, hax⟩

/-- Universal property of `baerClosure` for Baer elements `x`. -/
lemma baerClosure_le_iff {a x : L} (hx : IsBaer x) : baerClosure a ≤ x ↔ a ≤ x :=
  ⟨fun h ↦ (le_baerClosure a).trans h, fun h ↦ baerClosure_le_of_isBaer hx h⟩

/-- Proposition `\label{lclk}`(1): `baerClosure a` is the least Baer element above `a`. -/
theorem baerClosure_isLeast_isBaer (a : L) :
    IsLeast {x : L | IsBaer x ∧ a ≤ x} (baerClosure a) :=
  ⟨⟨isBaer_baerClosure a, le_baerClosure a⟩, fun _ hx ↦ baerClosure_le_of_isBaer hx.1 hx.2⟩

/-- Proposition `\label{lclk}`(2): `baerClosure a = a` if and only if `a` is a Baer element. -/
@[simp]
theorem baerClosure_eq_self_iff {a : L} : baerClosure a = a ↔ IsBaer a :=
  ⟨fun h ↦ h ▸ isBaer_baerClosure a,
   fun ha ↦ le_antisymm (baerClosure_le_of_isBaer ha le_rfl) (le_baerClosure a)⟩

/-- Forward direction of Proposition `\label{lclk}`(3): `baerClosure ⊤ = ⊤`. -/
@[simp, grind =]
theorem baerClosure_top : baerClosure (⊤ : L) = ⊤ :=
  baerClosure_eq_self_iff.mpr isBaer_top

/-- Sharp characterization of when `baerClosure a = ⊤ → a = ⊤` holds (Proposition
`\label{lclk}`(3)): it holds if and only if every proper element lies below a proper Baer
element. -/
theorem forall_baerClosure_eq_top_iff :
    (∀ a : L, baerClosure a = ⊤ → a = ⊤) ↔
      ∀ a : L, IsProper a → ∃ b : L, IsProper b ∧ IsBaer b ∧ a ≤ b := by
  constructor
  · intro h a ha
    refine ⟨baerClosure a, ?_, isBaer_baerClosure a, le_baerClosure a⟩
    rw [isProper_iff, lt_top_iff_ne_top]
    intro htop
    exact ha.ne (h a htop)
  · intro h a htop
    by_contra hne
    obtain ⟨b, hbprop, hbbaer, hab⟩ := h a (lt_top_iff_ne_top.mpr hne)
    have hle : baerClosure a ≤ b := baerClosure_le_of_isBaer hbbaer hab
    rw [htop] at hle
    exact hbprop.not_ge hle

/-- Sharp characterization of Proposition `\label{lclk}`(3) when `⊤` is compact:
`baerClosure a = ⊤ → a = ⊤` for all `a` if and only if every maximal element is a Baer
element. -/
theorem forall_baerClosure_eq_top_iff_all_isMaximal_isBaer (htop : IsCompactElement (⊤ : L)) :
    (∀ a : L, baerClosure a = ⊤ → a = ⊤) ↔ ∀ m : L, IsMaximal m → IsBaer m := by
  rw [forall_baerClosure_eq_top_iff]
  constructor
  · intro h m hm
    obtain ⟨b, hbprop, hbbaer, hmb⟩ := h m hm.1
    have hmeq : m = b := hm.2 b hmb hbprop
    rwa [hmeq]
  · intro h a ha
    obtain ⟨m, hm, ham⟩ := exists_isMaximal_le htop ha
    exact ⟨m, hm.1, h m hm, ham⟩

/-- Proposition `\label{lclk}`(5): `baerClosure` is monotone. -/
theorem baerClosure_mono {a b : L} (h : a ≤ b) : baerClosure a ≤ baerClosure b :=
  baerClosure_le_of_isBaer (isBaer_baerClosure b) (h.trans (le_baerClosure b))

/-- Proposition `\label{lclk}`(6): `baerClosure` is idempotent. -/
@[simp, grind =]
theorem baerClosure_baerClosure (a : L) : baerClosure (baerClosure a) = baerClosure a :=
  baerClosure_eq_self_iff.mpr (isBaer_baerClosure a)

/-- Proposition `\label{lclk}`(10): `baerClosure a ⊔ baerClosure b ≤ baerClosure (a ⊔ b)` and
`baerClosure (baerClosure a ⊔ baerClosure b) = baerClosure (a ⊔ b)`. -/
theorem sup_baerClosure_le_baerClosure_sup (a b : L) :
    baerClosure a ⊔ baerClosure b ≤ baerClosure (a ⊔ b) :=
  sup_le (baerClosure_mono le_sup_left) (baerClosure_mono le_sup_right)

/-- Second equality of Proposition `\label{lclk}`(10):
`baerClosure (baerClosure a ⊔ baerClosure b) = baerClosure (a ⊔ b)`. -/
@[simp, grind =]
theorem baerClosure_sup_baerClosure (a b : L) :
    baerClosure (baerClosure a ⊔ baerClosure b) = baerClosure (a ⊔ b) := by
  apply le_antisymm
  · exact (baerClosure_mono (sup_baerClosure_le_baerClosure_sup a b)).trans
      (baerClosure_baerClosure (a ⊔ b)).le
  · exact baerClosure_mono (sup_le_sup (le_baerClosure a) (le_baerClosure b))

end BaerClosureBasic

section BaerClosureQuantale

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Proposition `\label{lclk}`(4): `baerClosure ⊥ = ⊥`. -/
@[simp, grind =]
theorem baerClosure_bot : baerClosure (⊥ : L) = ⊥ :=
  baerClosure_eq_self_iff.mpr isBaer_bot

section ReducedCompact

variable [IsReduced L] [IsCompactlyGeneratedMul L]

/-- Proposition `\label{lclk}`(7): `radical a ≤ baerClosure a`. -/
theorem radical_le_baerClosure (a : L) : radical a ≤ baerClosure a := by
  have hbaer : IsBaer (baerClosure a) := isBaer_baerClosure a
  calc radical a ≤ radical (baerClosure a) := radical_mono (le_baerClosure a)
    _ = baerClosure a := hbaer.isRadical.symm

/-- Proposition `\label{lclk}`(8): `baerClosure (radical a) = baerClosure a`. -/
@[simp, grind =]
theorem baerClosure_radical (a : L) : baerClosure (radical a) = baerClosure a :=
  le_antisymm
    ((baerClosure_mono (radical_le_baerClosure a)).trans (baerClosure_baerClosure a).le)
    (baerClosure_mono (le_radical a))

/-- Proposition `\label{lclk}`(9): for every positive `n`, `baerClosure (a ^ n) = baerClosure a`. -/
theorem baerClosure_pow (a : L) {n : ℕ} (hn : 0 < n) :
    baerClosure (a ^ n) = baerClosure a := by
  apply le_antisymm
  · exact baerClosure_mono (pow_le_self a hn)
  · refine baerClosure_le_of_isBaer (isBaer_baerClosure (a ^ n)) ?_
    rw [le_iff_forall_isCompactElement]
    intro c hc hca
    have hpow : c ^ n ≤ baerClosure (a ^ n) :=
      (pow_mono hca n).trans (le_baerClosure (a ^ n))
    have hrad : c ≤ radical (baerClosure (a ^ n)) := le_sSup ⟨hc, n, hn, hpow⟩
    rwa [← (isBaer_baerClosure (a ^ n)).isRadical] at hrad

/-- Proposition `\label{lclk}`(11): `baerClosure (a * b) = baerClosure a ⊓ baerClosure b`. -/
theorem baerClosure_mul_eq_inf (a b : L) :
    baerClosure (a * b) = baerClosure a ⊓ baerClosure b := by
  apply le_antisymm
  · exact le_inf (baerClosure_mono (mul_le_left a b)) (baerClosure_mono (mul_le_right a b))
  · have heq := (isBaer_baerClosure (a * b)).eq_sInf_prime_baer
    conv_rhs => rw [heq]
    refine le_sInf ?_
    rintro p ⟨hp, hpbaer, habp⟩
    rcases hp.2 a b ((le_baerClosure (a * b)).trans habp) with hap | hbp
    · exact inf_le_left.trans (baerClosure_le_of_isBaer hpbaer hap)
    · exact inf_le_right.trans (baerClosure_le_of_isBaer hpbaer hbp)

/-- Proposition `\label{lclk}`(11): `baerClosure (a * b) = baerClosure (a ⊓ b)`. -/
theorem baerClosure_mul_eq_baerClosure_inf (a b : L) :
    baerClosure (a * b) = baerClosure (a ⊓ b) := by
  apply le_antisymm
  · exact baerClosure_mono (mul_le_inf a b)
  · rw [baerClosure_mul_eq_inf]
    exact baerClosure_le_of_isBaer
      (isBaer_inf (isBaer_baerClosure a) (isBaer_baerClosure b))
      (inf_le_inf (le_baerClosure a) (le_baerClosure b))

/-- Proposition `\label{lclk}`(11): `baerClosure (a ⊓ b) = baerClosure a ⊓ baerClosure b`. -/
theorem baerClosure_inf (a b : L) :
    baerClosure (a ⊓ b) = baerClosure a ⊓ baerClosure b := by
  rw [← baerClosure_mul_eq_baerClosure_inf, baerClosure_mul_eq_inf]

/-- Proposition `\label{lclk}`(12): if `L` is $B$-multiplicative, then
`baerClosure (a * b) = baerClosure a * baerClosure b`. -/
theorem baerClosure_mul_of_isBMultiplicative (hB : IsBMultiplicative L) (a b : L) :
    baerClosure (a * b) = baerClosure a * baerClosure b := by
  apply le_antisymm
  · have hmul : IsBaer (baerClosure a * baerClosure b) :=
      isBaer_mul_iff_isBMultiplicative.mpr hB (baerClosure a) (baerClosure b)
        (isBaer_baerClosure a) (isBaer_baerClosure b)
    exact baerClosure_le_of_isBaer hmul (mul_le_mul (le_baerClosure a) (le_baerClosure b))
  · rw [baerClosure_mul_eq_inf]
    exact mul_le_inf (baerClosure a) (baerClosure b)

end ReducedCompact

end BaerClosureQuantale

/-! ### Closedness Under Joins -/

section JoinClosedness

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Proposition `\label{cujo}`: TFAE equivalence of four criteria for Baer elements being closed
under joins. -/
theorem baer_sup_tfae :
    List.TFAE
      [∀ a b : L, IsBaer a → IsBaer b → IsBaer (a ⊔ b),
       ∀ a b : L, baerClosure (a ⊔ b) = baerClosure a ⊔ baerClosure b,
       ∀ S : Set L, (∀ a ∈ S, IsBaer a) → IsBaer (sSup S),
       ∀ S : Set L, baerClosure (sSup S) = sSup (baerClosure '' S)] := by
  classical
  tfae_have 1 → 3 := by
    intro hsup S hS c hc hcsup
    obtain ⟨t, hts, hct⟩ := hc.exists_le_finsetSup_of_le_isLUB (isLUB_sSup S) hcsup
    have hbaer_fin : ∀ u : Finset L, ↑u ⊆ S → IsBaer (u.sup id) := by
      intro u hu
      induction u using Finset.induction_on with
      | empty => simpa using (isBaer_bot (L := L))
      | @insert a u _ ih =>
        rw [Finset.coe_insert, Set.insert_subset_iff] at hu
        rw [Finset.sup_insert]
        exact hsup a (u.sup id) (hS a hu.1) (ih hu.2)
    exact (hbaer_fin t hts c hc hct).trans
      (Finset.sup_le fun a ha ↦ le_sSup (hts ha))
  tfae_have 3 → 4 := by
    intro hsSup S
    apply le_antisymm
    · refine baerClosure_le_of_isBaer (hsSup (baerClosure '' S) ?_) ?_
      · rintro _ ⟨a, _, rfl⟩
        exact isBaer_baerClosure a
      · exact sSup_le fun a ha ↦ (le_baerClosure a).trans (le_sSup ⟨a, ha, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨a, ha, rfl⟩
      exact baerClosure_mono (le_sSup ha)
  tfae_have 4 → 2 := by
    intro hsSup a b
    have h := hsSup {a, b}
    have himg : baerClosure '' ({a, b} : Set L) = {baerClosure a, baerClosure b} := by
      ext x
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨a, Or.inl rfl, rfl⟩
        · exact ⟨b, Or.inr rfl, rfl⟩
    rw [sSup_pair, himg, sSup_pair] at h
    exact h
  tfae_have 2 → 1 := by
    intro h a b ha hb
    rw [← baerClosure_eq_self_iff] at ha hb ⊢
    rw [h a b, ha, hb]
  tfae_finish

/-- Indexed-join form of Proposition `\label{cujo}`(3): if binary joins of Baer elements are
Baer, then arbitrary indexed joins of Baer elements are Baer. -/
theorem isBaer_iSup_of_sup_closed (hsup : ∀ a b : L, IsBaer a → IsBaer b → IsBaer (a ⊔ b))
    {ι : Sort*} {f : ι → L} (hf : ∀ i, IsBaer (f i)) : IsBaer (⨆ i, f i) := by
  have hiff :
      (∀ a b : L, IsBaer a → IsBaer b → IsBaer (a ⊔ b)) ↔
        ∀ S : Set L, (∀ a ∈ S, IsBaer a) → IsBaer (sSup S) :=
    (baer_sup_tfae (L := L)).out 1 3
  have hsSup := hiff.mp hsup (Set.range f) (by rintro _ ⟨i, rfl⟩; exact hf i)
  simpa [iSup] using hsSup

/-- Indexed-join form of Proposition `\label{cujo}`(4): if binary joins of Baer elements are
Baer, then `baerClosure` commutes with arbitrary indexed joins. -/
theorem baerClosure_iSup_of_sup_closed (hsup : ∀ a b : L, IsBaer a → IsBaer b → IsBaer (a ⊔ b))
    {ι : Sort*} (f : ι → L) : baerClosure (⨆ i, f i) = ⨆ i, baerClosure (f i) := by
  have hiff :
      (∀ a b : L, IsBaer a → IsBaer b → IsBaer (a ⊔ b)) ↔
        ∀ S : Set L, baerClosure (sSup S) = sSup (baerClosure '' S) :=
    (baer_sup_tfae (L := L)).out 1 4
  have hsSup := hiff.mp hsup (Set.range f)
  rw [iSup, hsSup, ← Set.range_comp]
  rfl

end JoinClosedness

/-! ### Baer Closures as Nuclei -/

section Nuclei

section SimmonsNucleusDefs

variable {L : Type*} [CompleteLattice L]

/-- A map `φ : L → L` is a *nucleus* in the sense of Simmons (`1978`, Definition 1) if it is
inflationary, idempotent, and preserves binary meets. -/
def IsSimmonsNucleus (φ : L → L) : Prop :=
  (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧ (∀ a b : L, φ (a ⊓ b) = φ a ⊓ φ b)

lemma isSimmonsNucleus_def (φ : L → L) :
    IsSimmonsNucleus φ =
      ((∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧ (∀ a b : L, φ (a ⊓ b) = φ a ⊓ φ b)) :=
  rfl

@[simp, grind =]
lemma isSimmonsNucleus_iff {φ : L → L} :
    IsSimmonsNucleus φ ↔
      (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧ (∀ a b : L, φ (a ⊓ b) = φ a ⊓ φ b) :=
  Iff.rfl

end SimmonsNucleusDefs

section NucleusDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- A map `φ : L → L` is a *(strict) quantic nucleus* in the sense of Section 4 (lines
556--559) if it is inflationary, idempotent, and satisfies `φ (a * b) = φ a * φ b`. -/
def IsQuanticNucleus (φ : L → L) : Prop :=
  (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧ (∀ a b : L, φ (a * b) = φ a * φ b)

lemma isQuanticNucleus_def (φ : L → L) :
    IsQuanticNucleus φ =
      ((∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧ (∀ a b : L, φ (a * b) = φ a * φ b)) :=
  rfl

@[simp, grind =]
lemma isQuanticNucleus_iff {φ : L → L} :
    IsQuanticNucleus φ ↔
      (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧ (∀ a b : L, φ (a * b) = φ a * φ b) :=
  Iff.rfl

/-- A map `φ : L → L` is a *(lax) quantic nucleus* in the sense of Niefield--Rosenthal
(`1988`, p. 218) if it is monotone, inflationary, idempotent, and satisfies
`φ a * φ b ≤ φ (a * b)`. -/
def IsLaxQuanticNucleus (φ : L → L) : Prop :=
  Monotone φ ∧ (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧
    (∀ a b : L, φ a * φ b ≤ φ (a * b))

lemma isLaxQuanticNucleus_def (φ : L → L) :
    IsLaxQuanticNucleus φ =
      (Monotone φ ∧ (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧
        (∀ a b : L, φ a * φ b ≤ φ (a * b))) :=
  rfl

@[simp, grind =]
lemma isLaxQuanticNucleus_iff {φ : L → L} :
    IsLaxQuanticNucleus φ ↔
      Monotone φ ∧ (∀ a : L, a ≤ φ a) ∧ (∀ a : L, φ (φ a) = φ a) ∧
        (∀ a b : L, φ a * φ b ≤ φ (a * b)) :=
  Iff.rfl

/-- Every monotone `IsQuanticNucleus` is an `IsLaxQuanticNucleus`. -/
lemma IsQuanticNucleus.toIsLaxQuanticNucleus {φ : L → L} (hφ : IsQuanticNucleus φ)
    (hmono : Monotone φ) : IsLaxQuanticNucleus φ :=
  ⟨hmono, hφ.1, hφ.2.1, fun a b ↦ (hφ.2.2 a b).ge⟩

/-- A map `φ : L → L` is a *multiplicative nucleus* in the sense of Section 4 (lines 569--573)
if it is a nucleus satisfying `φ a = ⊤ ↔ a = ⊤` and `φ (a * b) = φ (a ⊓ b) = φ a ⊓ φ b`. -/
def IsMultiplicativeNucleus (φ : L → L) : Prop :=
  IsSimmonsNucleus φ ∧ (∀ a : L, φ a = ⊤ ↔ a = ⊤) ∧
    (∀ a b : L, φ (a * b) = φ (a ⊓ b) ∧ φ (a ⊓ b) = φ a ⊓ φ b)

lemma isMultiplicativeNucleus_def (φ : L → L) :
    IsMultiplicativeNucleus φ =
      (IsSimmonsNucleus φ ∧ (∀ a : L, φ a = ⊤ ↔ a = ⊤) ∧
        (∀ a b : L, φ (a * b) = φ (a ⊓ b) ∧ φ (a ⊓ b) = φ a ⊓ φ b)) :=
  rfl

@[simp, grind =]
lemma isMultiplicativeNucleus_iff {φ : L → L} :
    IsMultiplicativeNucleus φ ↔
      IsSimmonsNucleus φ ∧ (∀ a : L, φ a = ⊤ ↔ a = ⊤) ∧
        (∀ a b : L, φ (a * b) = φ (a ⊓ b) ∧ φ (a ⊓ b) = φ a ⊓ φ b) :=
  Iff.rfl

/-- Proposition (lines 584--588, general quantic-nucleus form): any `IsQuanticNucleus φ`
satisfies `φ (a * b) = φ (a * φ b) = φ (φ a * b) = φ (φ a * φ b)`. -/
lemma IsQuanticNucleus.mul_identities {φ : L → L} (hφ : IsQuanticNucleus φ) (a b : L) :
    φ (a * b) = φ (a * φ b) ∧
    φ (a * φ b) = φ (φ a * b) ∧
    φ (φ a * b) = φ (φ a * φ b) := by
  have h1 : φ (a * φ b) = φ (a * b) := by rw [hφ.2.2, hφ.2.1, ← hφ.2.2]
  have h2 : φ (φ a * b) = φ (a * b) := by rw [hφ.2.2, hφ.2.1, ← hφ.2.2]
  have h3 : φ (φ a * φ b) = φ (a * b) := by rw [hφ.2.2, hφ.2.1, hφ.2.1, ← hφ.2.2]
  exact ⟨h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩

end NucleusDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
variable [IsReduced L] [IsCompactlyGeneratedMul L]

/-- Proposition (lines 561--567): if `L` is $B$-multiplicative, then `baerClosure` is a quantic
nucleus. -/
theorem isQuanticNucleus_baerClosure_of_isBMultiplicative (hB : IsBMultiplicative L) :
    IsQuanticNucleus (baerClosure : L → L) :=
  ⟨le_baerClosure, baerClosure_baerClosure, baerClosure_mul_of_isBMultiplicative hB⟩

/-- `baerClosure` bundled as a Mathlib `Nucleus L`. -/
def baerNucleus (M : Type*) [CommMonoid M] [CompleteLattice M] [IsQuantale M] [IsIntegral M]
    [IsReduced M] [IsCompactlyGeneratedMul M] : Nucleus M where
  toFun := baerClosure
  map_inf' := baerClosure_inf
  idempotent' a := (baerClosure_baerClosure a).le
  le_apply' := le_baerClosure

@[simp, grind =]
lemma baerNucleus_apply (a : L) : baerNucleus L a = baerClosure a := rfl

/-- First claim of Proposition (lines 574--580): `baerClosure` is always a nucleus in the sense
of Simmons (`1978`, Definition 1). -/
theorem isSimmonsNucleus_baerClosure : IsSimmonsNucleus (baerClosure : L → L) :=
  ⟨le_baerClosure, baerClosure_baerClosure, baerClosure_inf⟩

/-- Sharp characterization for the second claim of Proposition (lines 574--580): `baerClosure` is
a multiplicative nucleus if and only if every maximal element of `L` is a Baer element (see
`Counterexamples.lean` and `README.md#formalization-notes` for `OfFrame (Fin 3)` where this
condition fails). -/
theorem isMultiplicativeNucleus_baerClosure_iff :
    IsMultiplicativeNucleus (baerClosure : L → L) ↔ ∀ m : L, IsMaximal m → IsBaer m := by
  constructor
  · intro h
    exact (forall_baerClosure_eq_top_iff_all_isMaximal_isBaer
      IsCompactlyGeneratedMul.isCompactElement_top).mp fun a ha ↦ (h.2.1 a).mp ha
  · intro hm
    refine ⟨isSimmonsNucleus_baerClosure, fun a ↦ ⟨?_, fun h ↦ by rw [h, baerClosure_top]⟩,
      fun a b ↦ ⟨baerClosure_mul_eq_baerClosure_inf a b, baerClosure_inf a b⟩⟩
    exact (forall_baerClosure_eq_top_iff_all_isMaximal_isBaer
      IsCompactlyGeneratedMul.isCompactElement_top).mpr hm a

/-- Proposition (lines 584--588): `baerClosure` satisfies
`baerClosure (a * b) = baerClosure (a * baerClosure b) = baerClosure (baerClosure a * b) =
baerClosure (baerClosure a * baerClosure b)` (holding unconditionally, and in particular when
`L` is $B$-multiplicative). -/
theorem baerClosure_mul_identities (a b : L) :
    baerClosure (a * b) = baerClosure (a * baerClosure b) ∧
    baerClosure (a * baerClosure b) = baerClosure (baerClosure a * b) ∧
    baerClosure (baerClosure a * b) = baerClosure (baerClosure a * baerClosure b) := by
  have h1 : baerClosure (a * baerClosure b) = baerClosure (a * b) := by
    rw [baerClosure_mul_eq_inf, baerClosure_baerClosure, ← baerClosure_mul_eq_inf]
  have h2 : baerClosure (baerClosure a * b) = baerClosure (a * b) := by
    rw [baerClosure_mul_eq_inf, baerClosure_baerClosure, ← baerClosure_mul_eq_inf]
  have h3 : baerClosure (baerClosure a * baerClosure b) = baerClosure (a * b) := by
    rw [baerClosure_mul_eq_inf, baerClosure_baerClosure, baerClosure_baerClosure,
      ← baerClosure_mul_eq_inf]
  exact ⟨h1.symm, h1.trans h2.symm, h2.trans h3.symm⟩

/-- Pointwise identity `baerClosure (a * baerClosure b) = baerClosure (a * b)`. -/
@[simp, grind =]
lemma baerClosure_mul_baerClosure_right (a b : L) :
    baerClosure (a * baerClosure b) = baerClosure (a * b) :=
  (baerClosure_mul_identities a b).1.symm

/-- Pointwise identity `baerClosure (baerClosure a * b) = baerClosure (a * b)`. -/
@[simp, grind =]
lemma baerClosure_baerClosure_mul_left (a b : L) :
    baerClosure (baerClosure a * b) = baerClosure (a * b) :=
  ((baerClosure_mul_identities a b).1.trans (baerClosure_mul_identities a b).2.1).symm

/-- Pointwise identity `baerClosure (baerClosure a * baerClosure b) = baerClosure (a * b)`. -/
lemma baerClosure_baerClosure_mul_baerClosure (a b : L) :
    baerClosure (baerClosure a * baerClosure b) = baerClosure (a * b) :=
  ((baerClosure_mul_identities a b).1.trans
    ((baerClosure_mul_identities a b).2.1.trans (baerClosure_mul_identities a b).2.2)).symm

end Nuclei

/-! ### Multiplicative Lattice and Compact Frame Structures on $\mathfrak{B}(L)$ -/

section BaerFrameAndFactorization

/-- The sublattice $\mathfrak{B}(L)$ of Baer elements of `L`. -/
structure BaerElem (L : Type*) [CommMonoid L] [CompleteLattice L] where
  /-- Underlying element of `L`. -/
  val : L
  /-- Witness that the element is a Baer element. -/
  isBaer : IsBaer val

namespace BaerElem

section Core

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

@[ext]
lemma ext {x y : BaerElem L} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance : CoeOut (BaerElem L) L := ⟨BaerElem.val⟩

/-- `CompleteLattice` instance on `BaerElem L`, with meets inherited from `L` and joins given
by `baerClosure (sSup (BaerElem.val '' S))`. -/
instance instCompleteLattice : CompleteLattice (BaerElem L) where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  sup x y := ⟨baerClosure (x.val ⊔ y.val), isBaer_baerClosure _⟩
  le_sup_left _ _ := le_sup_left.trans (le_baerClosure _)
  le_sup_right _ _ := le_sup_right.trans (le_baerClosure _)
  sup_le _ _ z hxz hyz := baerClosure_le_of_isBaer z.isBaer (sup_le hxz hyz)
  inf x y := ⟨x.val ⊓ y.val, isBaer_inf x.isBaer y.isBaer⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨⊤, isBaer_top⟩
  le_top _ := le_top
  sInf S := ⟨sInf (BaerElem.val '' S), isBaer_sInf (fun _ ⟨x, _, hy⟩ ↦ hy ▸ x.isBaer)⟩
  isGLB_sInf S := ⟨fun x hx ↦ sInf_le ⟨x, hx, rfl⟩,
    fun _ hz ↦ le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  sSup S := ⟨baerClosure (sSup (BaerElem.val '' S)), isBaer_baerClosure _⟩
  isLUB_sSup S := ⟨fun x hx ↦ (le_sSup (Set.mem_image_of_mem BaerElem.val hx)).trans
      (le_baerClosure _),
    fun z hz ↦ baerClosure_le_of_isBaer z.isBaer
      (sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx))⟩
  bot := ⟨sInf (BaerElem.val '' Set.univ), isBaer_sInf (fun _ ⟨x, _, hy⟩ ↦ hy ▸ x.isBaer)⟩
  bot_le x := sInf_le ⟨x, Set.mem_univ x, rfl⟩

@[simp]
lemma coe_le_coe {x y : BaerElem L} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

@[simp, grind =]
lemma coe_top : ((⊤ : BaerElem L) : L) = ⊤ := rfl

@[simp, grind =]
lemma coe_inf (x y : BaerElem L) : ((x ⊓ y : BaerElem L) : L) = x.val ⊓ y.val := rfl

@[simp, grind =]
lemma coe_sup (x y : BaerElem L) : ((x ⊔ y : BaerElem L) : L) = baerClosure (x.val ⊔ y.val) := rfl

@[simp, grind =]
lemma coe_sSup (S : Set (BaerElem L)) :
    ((sSup S : BaerElem L) : L) = baerClosure (sSup (BaerElem.val '' S)) := rfl

@[simp, grind =]
lemma coe_sInf (S : Set (BaerElem L)) :
    ((sInf S : BaerElem L) : L) = sInf (BaerElem.val '' S) := rfl

@[simp, grind =]
lemma coe_iSup {ι : Sort*} (f : ι → BaerElem L) :
    ((⨆ i, f i : BaerElem L) : L) = baerClosure (⨆ i, (f i).val) := by
  change ((sSup (Set.range f) : BaerElem L) : L) =
    baerClosure (sSup (Set.range fun i ↦ (f i).val))
  rw [coe_sSup, ← Set.range_comp]
  rfl

end Core

section QuantaleStructure

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

@[simp, grind =]
lemma coe_bot : ((⊥ : BaerElem L) : L) = ⊥ := by
  change sInf (BaerElem.val '' Set.univ) = (⊥ : L)
  exact le_bot_iff.mp (sInf_le ⟨⟨⊥, isBaer_bot⟩, Set.mem_univ _, rfl⟩)

variable [IsReduced L] [IsCompactlyGeneratedMul L]

/-- Multiplication on `BaerElem L` given by `a ⊙ b := baerClosure (a * b)` (lines 591--592),
which coincides with `a ⊓ b`. -/
instance instCommMonoid : CommMonoid (BaerElem L) where
  mul x y := ⟨baerClosure (x.val * y.val), isBaer_baerClosure _⟩
  one := ⊤
  mul_assoc x y z := by
    apply ext
    change baerClosure (baerClosure (x.val * y.val) * z.val) =
      baerClosure (x.val * baerClosure (y.val * z.val))
    simp only [baerClosure_baerClosure_mul_left, baerClosure_mul_baerClosure_right, mul_assoc]
  one_mul x := by
    apply ext
    change baerClosure (⊤ * x.val) = x.val
    rw [top_mul, baerClosure_eq_self_iff]
    exact x.isBaer
  mul_one x := by
    apply ext
    change baerClosure (x.val * ⊤) = x.val
    rw [mul_top, baerClosure_eq_self_iff]
    exact x.isBaer
  mul_comm x y := by
    apply ext
    change baerClosure (x.val * y.val) = baerClosure (y.val * x.val)
    rw [mul_comm]

/-- On `BaerElem L`, the induced product `a * b = baerClosure (a.val * b.val)` equals
`a ⊓ b`. -/
@[simp, grind =]
lemma mul_eq_inf (x y : BaerElem L) : x * y = x ⊓ y := by
  apply ext
  change baerClosure (x.val * y.val) = x.val ⊓ y.val
  rw [baerClosure_mul_eq_inf, baerClosure_eq_self_iff.mpr x.isBaer,
    baerClosure_eq_self_iff.mpr y.isBaer]

lemma pow_eq_self (a : BaerElem L) {n : ℕ} (hn : 0 < n) : a ^ n = a := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    induction k with
    | zero => simp
    | succ m ih => rw [pow_succ, ih (Nat.succ_pos m), mul_eq_inf, inf_idem]

instance instIsIntegral : IsIntegral (BaerElem L) := ⟨rfl⟩

instance instIsReduced : IsReduced (BaerElem L) :=
  ⟨fun a _ hn hpow ↦ by rwa [pow_eq_self a hn] at hpow⟩

private lemma mul_sSup_distrib_aux (x : BaerElem L) (S : Set (BaerElem L)) :
    x * sSup S = ⨆ y ∈ S, x * y := by
  apply le_antisymm
  · rw [← coe_le_coe]
    change baerClosure (x.val * baerClosure (sSup (BaerElem.val '' S))) ≤ (⨆ y ∈ S, x * y).val
    rw [baerClosure_mul_baerClosure_right, mul_sSup_distrib]
    refine baerClosure_le_of_isBaer (⨆ y ∈ S, x * y).isBaer (iSup₂_le ?_)
    rintro _ ⟨y, hy, rfl⟩
    have hle : x.val * y.val ≤ (x * y).val := le_baerClosure (x.val * y.val)
    exact hle.trans (coe_le_coe.mpr (le_iSup₂_of_le y hy le_rfl))
  · refine iSup₂_le fun y hy ↦ ?_
    rw [mul_eq_inf, mul_eq_inf]
    exact inf_le_inf_left x (le_sSup hy)

/-- First part of Theorem (lines 591--593) and prerequisite for Theorem (line 602):
`BaerElem L` is a quantale (multiplicative lattice) under `a ⊙ b = baerClosure (a * b)`. -/
instance instIsQuantale : IsQuantale (BaerElem L) where
  mul_sSup_distrib := mul_sSup_distrib_aux
  sSup_mul_distrib S y := by
    rw [mul_comm]
    have h : (⨆ x ∈ S, y * x) = ⨆ x ∈ S, x * y :=
      iSup_congr fun x ↦ iSup_congr fun _ ↦ mul_comm y x
    rw [← h]
    exact mul_sSup_distrib_aux y S

/-- Theorem (line 598): `BaerElem L` is an `Order.Frame` (with `a ⊓ b = a * b`). -/
instance instOrderFrame : Order.Frame (BaerElem L) :=
  .ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun x S ↦ by
        rw [← mul_eq_inf, mul_sSup_distrib]
        refine iSup₂_le fun y hy ↦ ?_
        rw [mul_eq_inf]
        exact le_iSup₂_of_le y hy le_rfl }

/-- Theorem (lines 601--603): `BaerElem L` is a compact frame (`⊤` is compact in `BaerElem L`),
proved unconditionally via directedness of finite-subjoin Baer closures and compactness of `⊤`
in `L`. -/
theorem isCompactElement_top : IsCompactElement (⊤ : BaerElem L) := by
  classical
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup]
  intro S htop
  have htop' : (⊤ : L) ≤ baerClosure (sSup (BaerElem.val '' S)) := htop
  let D : Set L :=
    {x : L | ∃ F : Finset (BaerElem L), ↑F ⊆ S ∧ x = baerClosure (F.sup BaerElem.val)}
  have hDne : D.Nonempty := ⟨⊥, ∅, by simp, by simp⟩
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    refine ⟨baerClosure ((F₁ ∪ F₂).sup BaerElem.val),
      ⟨F₁ ∪ F₂, by simp [Finset.coe_union, Set.union_subset_iff, hF₁, hF₂], rfl⟩,
      baerClosure_mono (Finset.sup_mono Finset.subset_union_left),
      baerClosure_mono (Finset.sup_mono Finset.subset_union_right)⟩
  have hsSup_le_D : sSup (BaerElem.val '' S) ≤ sSup D := by
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    have haD : baerClosure a.val ∈ D := ⟨{a}, by simp [ha], by simp⟩
    exact (le_baerClosure a.val).trans (le_sSup haD)
  have hD_baer : IsBaer (sSup D) := by
    intro c hc hcsup
    obtain ⟨w, hwD, hcw⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le c).mp hc D hDne hDdir hcsup
    rcases hwD with ⟨F, hFS, rfl⟩
    exact ((isBaer_baerClosure _) c hc hcw).trans (le_sSup ⟨F, hFS, rfl⟩)
  have htop_le_D : (⊤ : L) ≤ sSup D :=
    htop'.trans (baerClosure_le_of_isBaer hD_baer hsSup_le_D)
  obtain ⟨w, hwD, htw⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le (⊤ : L)).mp
      IsCompactlyGeneratedMul.isCompactElement_top D hDne hDdir htop_le_D
  rcases hwD with ⟨F, hFS, rfl⟩
  refine ⟨F, hFS, ?_⟩
  change (⊤ : L) ≤ (F.sup id : BaerElem L).val
  have hsup_eq : (F.sup id : BaerElem L).val = baerClosure (F.sup BaerElem.val) := by
    clear htw hFS
    induction F using Finset.induction_on with
    | empty => simp
    | @insert a F _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, id_eq, coe_sup, ih]
      apply le_antisymm
      · calc baerClosure (a.val ⊔ baerClosure (F.sup BaerElem.val))
          _ ≤ baerClosure (baerClosure a.val ⊔ baerClosure (F.sup BaerElem.val)) :=
            baerClosure_mono (sup_le_sup_right (le_baerClosure a.val) _)
          _ = baerClosure (a.val ⊔ F.sup BaerElem.val) := baerClosure_sup_baerClosure _ _
      · exact baerClosure_mono (sup_le_sup_left (le_baerClosure _) _)
  rw [hsup_eq]
  exact htw

end QuantaleStructure

end BaerElem

section BaerHomAndFactorization

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]
variable [IsReduced L] [IsCompactlyGeneratedMul L]

/-- Theorem (lines 591--593): `baerClosure` as a surjective multiplicative lattice homomorphism
`L → BaerElem L`. -/
def baerClosureHom (M : Type*) [CommMonoid M] [CompleteLattice M] [IsQuantale M] [IsIntegral M]
    [IsReduced M] [IsCompactlyGeneratedMul M] : MulLatticeHom M (BaerElem M) where
  toFun a := ⟨baerClosure a, isBaer_baerClosure a⟩
  map_sup' a b := by
    apply BaerElem.ext
    change baerClosure (a ⊔ b) = baerClosure (baerClosure a ⊔ baerClosure b)
    exact (baerClosure_sup_baerClosure a b).symm
  map_inf' a b := by
    apply BaerElem.ext
    change baerClosure (a ⊓ b) = baerClosure a ⊓ baerClosure b
    exact baerClosure_inf a b
  map_mul' a b := by
    apply BaerElem.ext
    change baerClosure (a * b) = baerClosure (baerClosure a * baerClosure b)
    exact (baerClosure_baerClosure_mul_baerClosure a b).symm

@[simp, grind =]
lemma baerClosureHom_apply (a : L) : (baerClosureHom L a).val = baerClosure a := rfl

lemma baerClosureHom_surjective : Function.Surjective (baerClosureHom L) := by
  rintro ⟨x, hx⟩
  exact ⟨x, BaerElem.ext (baerClosure_eq_self_iff.mpr hx)⟩

lemma baerClosureHom_sSup (S : Set L) :
    baerClosureHom L (sSup S) = sSup (baerClosureHom L '' S) := by
  apply BaerElem.ext
  change baerClosure (sSup S) = baerClosure (sSup (BaerElem.val '' (baerClosureHom L '' S)))
  have himg : BaerElem.val '' (baerClosureHom L '' S) = baerClosure '' S := by
    ext x
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨baerClosureHom L a, ⟨a, ha, rfl⟩, rfl⟩
  rw [himg]
  apply le_antisymm
  · exact baerClosure_mono (sSup_le fun a ha ↦ (le_baerClosure a).trans (le_sSup ⟨a, ha, rfl⟩))
  · refine baerClosure_le_of_isBaer (isBaer_baerClosure _) ?_
    refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact baerClosure_mono (le_sSup ha)

end BaerHomAndFactorization

section NiefieldRosenthalFactorization

/-- Fixed-point quotient $L_j = \{x \in L \mid j(x) = x\}$ of a lax quantic nucleus `j`. -/
structure LaxNucleusFixed {L : Type*} (j : L → L) where
  /-- Underlying fixed point in `L`. -/
  val : L
  /-- Fixed-point witness `j val = val`. -/
  isFixed : j val = val

namespace LaxNucleusFixed

@[ext]
lemma ext {L : Type*} {j : L → L} {x y : LaxNucleusFixed j} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance {L : Type*} {j : L → L} : CoeOut (LaxNucleusFixed j) L := ⟨LaxNucleusFixed.val⟩

instance instPartialOrder {L : Type*} [PartialOrder L] {j : L → L} :
    PartialOrder (LaxNucleusFixed j) :=
  PartialOrder.lift LaxNucleusFixed.val (fun _ _ h ↦ ext h)

@[simp]
lemma coe_le_coe {L : Type*} [PartialOrder L] {j : L → L} {x y : LaxNucleusFixed j} :
    x.val ≤ y.val ↔ x ≤ y := Iff.rfl

section Order

variable {L : Type*} [CompleteLattice L] {j : L → L}

/-- `CompleteLattice` structure on `LaxNucleusFixed j` for a monotone inflationary idempotent
map `j` (in particular any `IsLaxQuanticNucleus j`). -/
@[instance_reducible]
def instCompleteLattice (hmono : Monotone j) (hle : ∀ x : L, x ≤ j x)
    (hidem : ∀ x : L, j (j x) = j x) : CompleteLattice (LaxNucleusFixed j) where
  __ := instPartialOrder
  sup x y := ⟨j (x.val ⊔ y.val), hidem _⟩
  le_sup_left _ _ := le_sup_left.trans (hle _)
  le_sup_right _ _ := le_sup_right.trans (hle _)
  sup_le _ _ z hxz hyz := by
    change j _ ≤ z.val
    rw [← z.isFixed]
    exact hmono (sup_le hxz hyz)
  inf x y := ⟨x.val ⊓ y.val, le_antisymm
    (le_inf ((hmono inf_le_left).trans x.isFixed.le) ((hmono inf_le_right).trans y.isFixed.le))
    (hle _)⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨⊤, top_unique (hle ⊤)⟩
  le_top _ := le_top
  sInf S := ⟨sInf (LaxNucleusFixed.val '' S), le_antisymm
    (le_sInf fun _ hy ↦ by
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hmono (@sInf_le L _ (LaxNucleusFixed.val '' S) x.val ⟨x, hx, rfl⟩)).trans
        x.isFixed.le)
    (hle _)⟩
  isGLB_sInf S := ⟨fun x hx ↦ sInf_le ⟨x, hx, rfl⟩,
    fun _ hz ↦ le_sInf (by rintro _ ⟨x, hx, rfl⟩; exact hz hx)⟩
  sSup S := ⟨j (sSup (LaxNucleusFixed.val '' S)), hidem _⟩
  isLUB_sSup S := ⟨fun x hx ↦ (le_sSup (Set.mem_image_of_mem LaxNucleusFixed.val hx)).trans (hle _),
    fun z hz ↦ by
      change j _ ≤ z.val
      rw [← z.isFixed]
      exact hmono (sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact hz hx))⟩
  bot := ⟨j ⊥, hidem ⊥⟩
  bot_le x := by
    change j ⊥ ≤ x.val
    rw [← x.isFixed]
    exact hmono bot_le

end Order

section Monoid

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] {j : L → L}

/-- `CommMonoid` structure on `LaxNucleusFixed j` via `x ⊙ y = j (x * y)`. -/
@[instance_reducible]
def instCommMonoid (hj : IsLaxQuanticNucleus j) : CommMonoid (LaxNucleusFixed j) where
  mul x y := ⟨j (x.val * y.val), hj.2.2.1 _⟩
  one := ⟨j 1, hj.2.2.1 1⟩
  mul_assoc x y z := by
    apply ext
    have hmul : ∀ a b : L, j (j a * j b) = j (a * b) := fun a b ↦
      le_antisymm
        (hj.2.2.1 (a * b) ▸ hj.1 (hj.2.2.2 a b))
        (hj.1 (mul_le_mul (hj.2.1 a) (hj.2.1 b)))
    calc j (j (x.val * y.val) * z.val) = j (j (x.val * y.val) * j z.val) := by rw [z.isFixed]
      _ = j (x.val * y.val * z.val) := hmul _ _
      _ = j (x.val * (y.val * z.val)) := by rw [mul_assoc]
      _ = j (j x.val * j (y.val * z.val)) := (hmul _ _).symm
      _ = j (x.val * j (y.val * z.val)) := by rw [x.isFixed]
  one_mul x := by
    apply ext
    have hmul : j (j 1 * j x.val) = j (1 * x.val) :=
      le_antisymm
        (hj.2.2.1 (1 * x.val) ▸ hj.1 (hj.2.2.2 1 x.val))
        (hj.1 (mul_le_mul (hj.2.1 1) (hj.2.1 x.val)))
    calc j (j 1 * x.val) = j (j 1 * j x.val) := by rw [x.isFixed]
      _ = j (1 * x.val) := hmul
      _ = j x.val := by rw [one_mul]
      _ = x.val := x.isFixed
  mul_one x := by
    apply ext
    have hmul : j (j x.val * j 1) = j (x.val * 1) :=
      le_antisymm
        (hj.2.2.1 (x.val * 1) ▸ hj.1 (hj.2.2.2 x.val 1))
        (hj.1 (mul_le_mul (hj.2.1 x.val) (hj.2.1 1)))
    calc j (x.val * j 1) = j (j x.val * j 1) := by rw [x.isFixed]
      _ = j (x.val * 1) := hmul
      _ = j x.val := by rw [mul_one]
      _ = x.val := x.isFixed
  mul_comm x y := by
    apply ext
    change j (x.val * y.val) = j (y.val * x.val)
    rw [mul_comm]

/-- `IsQuantale` structure on `LaxNucleusFixed j`. -/
lemma isQuantale_laxNucleusFixed (hj : IsLaxQuanticNucleus j) :
    @IsQuantale (LaxNucleusFixed j) (instCommMonoid hj).toSemigroup
      (instCompleteLattice hj.1 hj.2.1 hj.2.2.1) := by
  let cl := instCompleteLattice hj.1 hj.2.1 hj.2.2.1
  let cm := instCommMonoid hj
  have hle_iSup₂ : ∀ {x z : LaxNucleusFixed j} {S : Set (LaxNucleusFixed j)}
      {f : LaxNucleusFixed j → LaxNucleusFixed j},
      (∀ y ∈ S, f y ≤ z) →
      (@iSup _ _ cl.toSupSet fun y ↦
        @iSup _ _ cl.toSupSet fun (_ : y ∈ S) ↦ f y) ≤ z := by
    intro x z S f hfz
    refine (cl.isLUB_sSup _).2 ?_
    rintro _ ⟨y, rfl⟩
    refine (cl.isLUB_sSup _).2 ?_
    rintro _ ⟨hy, rfl⟩
    exact hfz y hy
  have hiSup₂_ge : ∀ {S : Set (LaxNucleusFixed j)}
      {f : LaxNucleusFixed j → LaxNucleusFixed j} {y : LaxNucleusFixed j},
      y ∈ S →
      f y ≤ (@iSup _ _ cl.toSupSet fun y ↦
        @iSup _ _ cl.toSupSet fun (_ : y ∈ S) ↦ f y) := by
    intro S f y hy
    have h1 : f y ≤ @iSup _ _ cl.toSupSet fun (_ : y ∈ S) ↦ f y :=
      (cl.isLUB_sSup _).1 ⟨hy, rfl⟩
    have h2 : (@iSup _ _ cl.toSupSet fun (_ : y ∈ S) ↦ f y) ≤
        (@iSup _ _ cl.toSupSet fun y ↦
          @iSup _ _ cl.toSupSet fun (_ : y ∈ S) ↦ f y) :=
      (cl.isLUB_sSup _).1 ⟨y, rfl⟩
    exact h1.trans h2
  have hdist : ∀ (x : LaxNucleusFixed j) (S : Set (LaxNucleusFixed j)),
      @Mul.mul (LaxNucleusFixed j) cm.toMul x (@sSup _ cl.toSupSet S) =
        @iSup _ _ cl.toSupSet (fun y ↦
          @iSup _ _ cl.toSupSet (fun (_ : y ∈ S) ↦ @Mul.mul _ cm.toMul x y)) := by
    intro x S
    apply le_antisymm
    · rw [← coe_le_coe]
      change j (x.val * j (sSup (LaxNucleusFixed.val '' S))) ≤
        (@iSup _ _ cl.toSupSet (fun y ↦
          @iSup _ _ cl.toSupSet (fun (_ : y ∈ S) ↦ @Mul.mul _ cm.toMul x y))).val
      have hmul : ∀ a b : L, j (j a * j b) = j (a * b) := fun a b ↦
        le_antisymm (hj.2.2.1 (a * b) ▸ hj.1 (hj.2.2.2 a b))
          (hj.1 (mul_le_mul (hj.2.1 a) (hj.2.1 b)))
      have hlhs : j (x.val * j (sSup (LaxNucleusFixed.val '' S))) =
          j (x.val * sSup (LaxNucleusFixed.val '' S)) := by
        calc j (x.val * j (sSup (LaxNucleusFixed.val '' S)))
          _ = j (j x.val * j (sSup (LaxNucleusFixed.val '' S))) := by rw [x.isFixed]
          _ = j (x.val * sSup (LaxNucleusFixed.val '' S)) := hmul _ _
      rw [hlhs, mul_sSup_distrib,
        ← (@iSup _ _ cl.toSupSet (fun y ↦
          @iSup _ _ cl.toSupSet (fun (_ : y ∈ S) ↦ @Mul.mul _ cm.toMul x y))).isFixed]
      refine hj.1 (iSup₂_le ?_)
      rintro _ ⟨y, hy, rfl⟩
      have hle : x.val * y.val ≤ (@Mul.mul _ cm.toMul x y).val := hj.2.1 _
      exact hle.trans (coe_le_coe.mpr (hiSup₂_ge hy))
    · refine hle_iSup₂ (x := x) fun y hy ↦ ?_
      change j (x.val * y.val) ≤ j (x.val * (@sSup _ cl.toSupSet S).val)
      exact hj.1 (mul_le_mul_left' (coe_le_coe.mpr ((cl.isLUB_sSup S).1 hy)) x.val)
  refine
    { mul_sSup_distrib := hdist
      sSup_mul_distrib := fun S y ↦ by
        have hcomm : ∀ a b : LaxNucleusFixed j,
            @Mul.mul _ cm.toMul a b = @Mul.mul _ cm.toMul b a := cm.mul_comm
        change @Mul.mul _ cm.toMul (@sSup _ cl.toSupSet S) y =
          @iSup _ _ cl.toSupSet (fun x ↦
            @iSup _ _ cl.toSupSet (fun (_ : x ∈ S) ↦ @Mul.mul _ cm.toMul x y))
        rw [hcomm (@sSup _ cl.toSupSet S) y]
        have h : (@iSup _ _ cl.toSupSet (fun x ↦
            @iSup _ _ cl.toSupSet (fun (_ : x ∈ S) ↦ @Mul.mul _ cm.toMul y x))) =
            (@iSup _ _ cl.toSupSet (fun x ↦
              @iSup _ _ cl.toSupSet (fun (_ : x ∈ S) ↦ @Mul.mul _ cm.toMul x y))) := by
          apply le_antisymm
          · exact hle_iSup₂ (x := y) fun x hx ↦
              by rw [hcomm y x]; exact hiSup₂_ge (f := fun z ↦ @Mul.mul _ cm.toMul z y) hx
          · exact hle_iSup₂ (x := y) fun x hx ↦
              by rw [hcomm x y]; exact hiSup₂_ge (f := fun z ↦ @Mul.mul _ cm.toMul y z) hx
        rw [hdist y S]
        exact h }

end Monoid

end LaxNucleusFixed

/-- Sharp Niefield--Rosenthal factorization (`[NR88, Theorem 2.1]`): every surjective
multiplicative lattice homomorphism `φ : MulLatticeHom L M` preserving arbitrary `sSup`
arises up to order-and-multiplication isomorphism from its induced lax quantic nucleus
`j x := sSup {y : L | φ y ≤ φ x}` on `L` (whereas without arbitrary-join preservation or
under the strict equality `φ (a * b) = φ a * φ b`, counterexamples exist in
`Counterexamples.lean`). -/
theorem surjective_completeMulLatticeHom_factorization {L M : Type*}
    [CommMonoid L] [CompleteLattice L]
    [CommMonoid M] [CompleteLattice M]
    (φ : MulLatticeHom L M) (hsurj : Function.Surjective φ)
    (hsSup : ∀ S : Set L, φ (sSup S) = sSup (φ '' S)) :
    let j : L → L := fun x ↦ sSup {y : L | φ y ≤ φ x}
    ∃ hj : IsLaxQuanticNucleus j,
      ∃ e : LaxNucleusFixed j ≃o M,
        (∀ x : L, e ⟨j x, hj.2.2.1 x⟩ = φ x) ∧
        (∀ a b : LaxNucleusFixed j,
          e ⟨j (a.val * b.val), hj.2.2.1 (a.val * b.val)⟩ = e a * e b) := by
  intro j
  have hφj : ∀ x : L, φ (j x) = φ x := fun x ↦ by
    change φ (sSup {y : L | φ y ≤ φ x}) = φ x
    rw [hsSup]
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨x, le_rfl, rfl⟩)
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hj_mono : Monotone j := fun x y hxy ↦
    sSup_le_sSup fun z hz ↦ hz.trans (φ.monotone hxy)
  have hj_le : ∀ x : L, x ≤ j x := fun x ↦ le_sSup le_rfl
  have hj_idem : ∀ x : L, j (j x) = j x := fun x ↦ by
    change sSup {y : L | φ y ≤ φ (j x)} = sSup {y : L | φ y ≤ φ x}
    simp only [hφj]
  have hj_mul : ∀ a b : L, j a * j b ≤ j (a * b) := fun a b ↦ by
    refine le_sSup ?_
    change φ (j a * j b) ≤ φ (a * b)
    rw [φ.map_mul, hφj, hφj, ← φ.map_mul]
  refine ⟨⟨hj_mono, hj_le, hj_idem, hj_mul⟩, ?_⟩
  have hinv_mem : ∀ m : M, j (sSup {y : L | φ y ≤ m}) = sSup {y : L | φ y ≤ m} := fun m ↦ by
    obtain ⟨x₀, rfl⟩ := hsurj m
    exact hj_idem x₀
  have hφ_inv : ∀ m : M, φ (sSup {y : L | φ y ≤ m}) = m := fun m ↦ by
    obtain ⟨x₀, rfl⟩ := hsurj m
    exact hφj x₀
  let e : LaxNucleusFixed j ≃o M :=
    { toFun := fun x ↦ φ x.val
      invFun := fun m ↦ ⟨sSup {y : L | φ y ≤ m}, hinv_mem m⟩
      left_inv := fun x ↦ by
        apply LaxNucleusFixed.ext
        change sSup {y : L | φ y ≤ φ x.val} = x.val
        exact x.isFixed
      right_inv := fun m ↦ hφ_inv m
      map_rel_iff' := by
        intro x y
        constructor
        · intro hxy
          change x.val ≤ y.val
          rw [← y.isFixed]
          exact le_sSup (s := {z : L | φ z ≤ φ y.val}) hxy
        · exact fun hxy ↦ φ.monotone hxy }
  exact ⟨e, fun x ↦ hφj x, fun a b ↦ by
    change φ (j (a.val * b.val)) = φ a.val * φ b.val
    rw [hφj, φ.map_mul]⟩

end NiefieldRosenthalFactorization

end BaerFrameAndFactorization

/-! ### Maximal, Prime, Semiprime, and Meet-Irreducible Baer Elements -/

section DistinguishedBaerElements

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- True "only if" direction of Proposition (lines 607--617): every maximal element of `L` that
is a Baer element is maximal among proper Baer elements of `L`. -/
theorem maximal_isBaer_of_isMaximal {m : L} (hb : IsBaer m) (hm : IsMaximal m) :
    Maximal (fun x ↦ IsBaer x ∧ IsProper x) m := by
  refine ⟨⟨hb, hm.1⟩, fun x hx hmx ↦ ?_⟩
  exact (hm.2 x hmx hx.2).symm.le

/-- Sharp repaired form of Proposition (lines 607--617): under the condition
`∀ a, baerClosure a = ⊤ → a = ⊤` (equivalently `∀ x, IsMaximal x → IsBaer x` when `⊤` is
compact), a Baer element `m` is maximal in `L` if and only if `m` is maximal among proper Baer
elements of `L`. (See `Counterexamples.lean` and `README.md#formalization-notes` for
`OfFrame (Fin 3)` showing the
hypothesis cannot be omitted.) -/
theorem isMaximal_iff_maximal_isBaer_of_baerClosure_eq_top
    (hckr : ∀ a : L, baerClosure a = ⊤ → a = ⊤) {m : L} (hm : IsBaer m) :
    IsMaximal m ↔ Maximal (fun x ↦ IsBaer x ∧ IsProper x) m := by
  constructor
  · exact fun hmax ↦ maximal_isBaer_of_isMaximal hm hmax
  · rintro ⟨⟨_, hmprop⟩, hmax⟩
    refine ⟨hmprop, fun a hma haprop ↦ ?_⟩
    by_contra hne
    have hca_lt : baerClosure a < ⊤ :=
      lt_top_iff_ne_top.mpr fun htop ↦ haprop.ne (hckr a htop)
    have hm_le_ca : m ≤ baerClosure a := hma.trans (le_baerClosure a)
    have hca_le_m : baerClosure a ≤ m :=
      hmax ⟨isBaer_baerClosure a, hca_lt⟩ hm_le_ca
    exact hne (le_antisymm hma ((le_baerClosure a).trans hca_le_m))

variable [IsQuantale L] [IsIntegral L] [IsReduced L] [IsCompactlyGeneratedMul L]

/-- Corollary (lines 621--623): every maximal proper Baer element in `L` is prime (holding
unconditionally under the standing hypotheses). -/
theorem isPrime_of_maximal_isBaer_proper {m : L}
    (hm : Maximal (fun x ↦ IsBaer x ∧ IsProper x) m) : IsPrime m := by
  have hm_lt : m < ⊤ := hm.prop.2
  have heq : m = sInf {p : L | IsPrime p ∧ IsBaer p ∧ m ≤ p} := hm.prop.1.eq_sInf_prime_baer
  have hne : {p : L | IsPrime p ∧ IsBaer p ∧ m ≤ p}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty.mp hempty, sInf_empty] at heq
    exact hm_lt.ne heq
  obtain ⟨p, hp, hpbaer, hmp⟩ := hne
  have hpm : p ≤ m := hm.2 ⟨hpbaer, hp.1⟩ hmp
  rwa [le_antisymm hmp hpm]

/-- Generalized Proposition `\label{pebe}`(1) (lines 627--630): for a proper Baer element `p`,
primeness can be tested on Baer elements `x, y` (without needing `L` to be
$B$-multiplicative). -/
theorem isPrime_iff_baer_of_isBaer {p : L} (hp_baer : IsBaer p) (hp_proper : IsProper p) :
    IsPrime p ↔ ∀ x y : L, IsBaer x → IsBaer y → x * y ≤ p → x ≤ p ∨ y ≤ p := by
  constructor
  · exact fun hp x y _ _ hxy ↦ hp.2 x y hxy
  · intro h
    refine ⟨hp_proper, fun x y hxy ↦ ?_⟩
    have hmul_le : baerClosure x * baerClosure y ≤ p := by
      calc baerClosure x * baerClosure y ≤ baerClosure x ⊓ baerClosure y := mul_le_inf _ _
        _ = baerClosure (x * y) := (baerClosure_mul_eq_inf x y).symm
        _ ≤ p := baerClosure_le_of_isBaer hp_baer hxy
    rcases h (baerClosure x) (baerClosure y) (isBaer_baerClosure x)
        (isBaer_baerClosure y) hmul_le with hx | hy
    · exact Or.inl ((le_baerClosure x).trans hx)
    · exact Or.inr ((le_baerClosure y).trans hy)

/-- Unconditional proper-included form of Proposition `\label{pebe}`(1): a Baer element `p` is
prime iff `p` is proper and satisfies the prime condition on Baer elements. -/
theorem isPrime_iff_isProper_and_baer_of_isBaer {p : L} (hp_baer : IsBaer p) :
    IsPrime p ↔
      IsProper p ∧ ∀ x y : L, IsBaer x → IsBaer y → x * y ≤ p → x ≤ p ∨ y ≤ p :=
  ⟨fun hp ↦ ⟨hp.1, (isPrime_iff_baer_of_isBaer hp_baer hp.1).mp hp⟩,
   fun ⟨hprop, h⟩ ↦ (isPrime_iff_baer_of_isBaer hp_baer hprop).mpr h⟩

/-- Generalized Proposition `\label{pebe}`(2) (lines 627--634): a Baer element `q` is semiprime
if and only if `x ^ 2 ≤ q` implies `x ≤ q` for all Baer elements `x` (without needing `L` to be
$B$-multiplicative). -/
theorem isSemiprime_iff_baer_of_isBaer {q : L} (hq_baer : IsBaer q) :
    IsSemiprime q ↔ ∀ x : L, IsBaer x → x ^ 2 ≤ q → x ≤ q := by
  constructor
  · exact fun hq x _ hx ↦ hq x hx
  · intro h x hx
    have hsq_le : baerClosure x ^ 2 ≤ q := by
      calc baerClosure x ^ 2 = baerClosure x * baerClosure x := sq (baerClosure x)
        _ ≤ baerClosure x := mul_le_left _ _
        _ = baerClosure (x ^ 2) := (baerClosure_pow x (by decide)).symm
        _ ≤ q := baerClosure_le_of_isBaer hq_baer hx
    exact (le_baerClosure x).trans (h (baerClosure x) (isBaer_baerClosure x) hsq_le)

/-- Proposition (lines 647--655): a Baer element `s` is meet-irreducible if and only if
`x ⊓ y ≤ s` implies `x ≤ s` or `y ≤ s` for all Baer elements `x, y`. -/
theorem isMeetIrreducible_iff_baer_of_isBaer {s : L} (hs_baer : IsBaer s) :
    IsMeetIrreducible s ↔ ∀ x y : L, IsBaer x → IsBaer y → x ⊓ y ≤ s → x ≤ s ∨ y ≤ s := by
  constructor
  · exact fun hs x y _ _ hxy ↦ hs x y hxy
  · intro h a b hab
    have hinf_le : baerClosure a ⊓ baerClosure b ≤ s := by
      rw [← baerClosure_inf]
      exact baerClosure_le_of_isBaer hs_baer hab
    rcases h (baerClosure a) (baerClosure b) (isBaer_baerClosure a)
        (isBaer_baerClosure b) hinf_le with ha | hb
    · exact Or.inl ((le_baerClosure a).trans ha)
    · exact Or.inr ((le_baerClosure b).trans hb)

end DistinguishedBaerElements

end Papers.arxiv_2405_11665
