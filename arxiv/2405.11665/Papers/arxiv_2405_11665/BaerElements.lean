module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami and Themba Dube, "Revisiting Baer elements", arXiv:2405.11665 (v1),
https://arxiv.org/abs/2405.11665v1 (published in Int. Electron. J. Algebra, 37 (2025), pp. 201-219).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.MultiplicativeLattice.Basic
public import Mathlib.Tactic.TFAE

import Mathlib.Order.Zorn

/-!
# Baer Elements, $z$-Elements, Domains, and Homomorphisms (`arXiv:2405.11665`, Section 3)

This module formalizes Section 3 of Amartya Goswami and Themba Dube, *Revisiting Baer elements*
(`arXiv:2405.11665`): the definition and equivalent characterizations of Baer elements in
reduced, compactly generated multiplicative lattices (with `⊤` compact and products of compact
elements compact), closure under meets, residuals, and finite products (`IsBMultiplicative`),
contraction under strong homomorphisms (with the concrete $\mathbf{2} \to \mathbf{3}$ witness),
the characterization of lattices where every Baer element is a compact $z$-element
(`IsCompactZElement`), the semisimple algebraic-frame corollary, the domain characterization,
and the relations between prime, maximal, and Baer elements.

## Main declarations

- `Papers.arxiv_2405_11665.IsBaer`, `Papers.arxiv_2405_11665.baerSet`:
  Baer elements ($c \in \mathfrak{C}(L),\; c \le a \implies c^{\perp\perp} \le a$).
- `Papers.arxiv_2405_11665.isBaer_iff_ann_eq`,
  `Papers.arxiv_2405_11665.IsBaer.isRadical`,
  `Papers.arxiv_2405_11665.IsBaer.isMinimalPrimeOver_isBaer`,
  `Papers.arxiv_2405_11665.IsBaer.eq_sInf_prime_baer`,
  `Papers.arxiv_2405_11665.isBaer_bot`,
  `Papers.arxiv_2405_11665.isBaer_top`,
  `Papers.arxiv_2405_11665.isBaer_iInf`: Proposition `\label{epbe}` (1)--(6).
- `Papers.arxiv_2405_11665.isBaer_iff_ann_le`,
  `Papers.arxiv_2405_11665.isBaer_iff_eq_sSup_ann_ann`,
  `Papers.arxiv_2405_11665.isBaer_tfae`: equivalent characterizations and Remark
  `\label{edbe}`.
- `Papers.arxiv_2405_11665.isBaer_of_isBaer_iInf_coprime`: Proposition `\label{mibe}`
  (pairwise comaximal finite meet decomposition).
- `Papers.arxiv_2405_11665.IsBMultiplicative`,
  `Papers.arxiv_2405_11665.isBaer_mul_iff_isBMultiplicative`: Theorem `\label{cup}`
  and definition of $B$-multiplicative lattices.
- `Papers.arxiv_2405_11665.IsBaer.residual`,
  `Papers.arxiv_2405_11665.isBaer_ann`,
  `Papers.arxiv_2405_11665.isBaer_residual_examples`: Proposition `\label{rpb}` (1)--(3).
- `Papers.arxiv_2405_11665.IsStrongHom`,
  `Papers.arxiv_2405_11665.twoToThreeHom`,
  `Papers.arxiv_2405_11665.isStrongHom_twoToThreeHom`,
  `Papers.arxiv_2405_11665.not_surjective_twoToThreeHom`,
  `Papers.arxiv_2405_11665.isBaer_of_map_isBaer`: Example, definition of strong
  homomorphism, and Theorem `\label{bep1}`.
- `Papers.arxiv_2405_11665.maxAbove`, `Papers.arxiv_2405_11665.maxInf`,
  `Papers.arxiv_2405_11665.IsZElement`,
  `Papers.arxiv_2405_11665.IsCompactZElement`,
  `Papers.arxiv_2405_11665.isZElement_tfae`,
  `Papers.arxiv_2405_11665.isCompactZElement_tfae`,
  `Papers.arxiv_2405_11665.forall_isBaer_imp_isCompactZElement_iff_isSemisimple`,
  `Papers.arxiv_2405_11665.algebraicFrame_baer_imp_isCompactZElement_of_isSemisimple`:
  $z$-elements, compact $z$-elements, Theorem `\label{beiz}`, and the semisimple algebraic-frame
  corollary.
- `Papers.arxiv_2405_11665.isDomain_iff_baer_eq_bot_or_top`,
  `Papers.arxiv_2405_11665.isDomain_iff_no_proper_nonzero_baer`: Theorem `\label{cdbe}`
  (sharp characterization, noting `⊤` is always a Baer element).
- `Papers.arxiv_2405_11665.isBaer_or_isBaer_of_inf_prime`,
  `Papers.arxiv_2405_11665.isBaer_and_isBaer_of_incomparable_primes`,
  `Papers.arxiv_2405_11665.isBaer_and_isBaer_of_not_le_maximal`,
  `Papers.arxiv_2405_11665.isBaer_or_maximal_baer_below_isPrime`:
  Proposition `\label{pmb}` (1)--(4).

## Source correspondence

All references are to `main.tex` (`arXiv:2405.11665`, Section 3,
`\label{zid}`, lines 200--449):
- Definition of Baer element (line 203): `IsBaer`, `baerSet`.
- `\label{epbe}` (lines 208--233): `isBaer_iff_ann_eq`, `IsBaer.isRadical`,
  `IsBaer.isMinimalPrimeOver_isBaer`, `IsBaer.eq_sInf_prime_baer`, `isBaer_bot`, `isBaer_top`,
  `isBaer_iInf`.
- Unlabelled Proposition (lines 237--245): `isBaer_iff_ann_le`.
- Unlabelled Proposition (lines 250--267): `isBaer_iff_eq_sSup_ann_ann`.
- `\label{edbe}` (lines 269--285): `isBaer_tfae`.
- `\label{mibe}` (lines 289--300): `isBaer_of_isBaer_iInf_coprime`.
- `\label{cup}` & Definition of $B$-multiplicative lattice (lines 304--318): `IsBMultiplicative`,
  `isBaer_mul_iff_isBMultiplicative`.
- `\label{rpb}` (lines 322--342): `IsBaer.residual`, `isBaer_ann`, `isBaer_residual_examples`.
- Example, Definition of strong homomorphism, `\label{bep1}` (lines 346--370): `twoToThreeHom`,
  `isStrongHom_twoToThreeHom`, `not_surjective_twoToThreeHom`, `IsStrongHom`,
  `isBaer_of_map_isBaer`.
- Definition of $z$-element & Remark (lines 373--386): `maxAbove`, `maxInf`, `IsZElement`,
  `IsCompactZElement`, `isZElement_tfae`, `isCompactZElement_tfae`.
- `\label{beiz}` & Corollary (lines 390--406):
  `forall_isBaer_imp_isCompactZElement_iff_isSemisimple`,
  `algebraicFrame_baer_imp_isCompactZElement_of_isSemisimple`.
- `\label{cdbe}` (lines 414--421): `isDomain_iff_baer_eq_bot_or_top`,
  `isDomain_iff_no_proper_nonzero_baer`.
- `\label{pmb}` (lines 425--448): `isBaer_or_isBaer_of_inf_prime`,
  `isBaer_and_isBaer_of_incomparable_primes`, `isBaer_and_isBaer_of_not_le_maximal`,
  `isBaer_or_maximal_baer_below_isPrime`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11665

open MultiplicativeLattice

/-! ### Definition and Equivalent Characterizations of Baer Elements -/

section DefAndEquiv

section BasicDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- An element `a` of a multiplicative lattice `L` is a *Baer element* if for every compact
element `c ≤ a`, its double annihilator satisfies `c⊥⊥ ≤ a`. -/
def IsBaer (a : L) : Prop :=
  ∀ c : L, IsCompactElement c → c ≤ a → ann (ann c) ≤ a

/-- Unfolding equation for `IsBaer`. -/
lemma isBaer_def (a : L) :
    IsBaer a = (∀ c : L, IsCompactElement c → c ≤ a → ann (ann c) ≤ a) := rfl

@[simp, grind =]
lemma isBaer_iff {a : L} :
    IsBaer a ↔ ∀ c : L, IsCompactElement c → c ≤ a → ann (ann c) ≤ a := Iff.rfl

/-- The set $\mathfrak{B}(L)$ of all Baer elements of `L`. -/
def baerSet (M : Type*) [CommMonoid M] [CompleteLattice M] : Set M :=
  {a : M | IsBaer a}

/-- Unfolding equation for `baerSet`. -/
lemma baerSet_def : baerSet L = {a : L | IsBaer a} := rfl

@[simp, grind =]
lemma mem_baerSet_iff {a : L} : a ∈ baerSet L ↔ IsBaer a := Iff.rfl

/-- Proposition `\label{epbe}`(5): `⊤` is a Baer element. -/
theorem isBaer_top : IsBaer (⊤ : L) := fun _ _ _ ↦ le_top

/-- Proposition `\label{epbe}`(6): Baer elements are closed under arbitrary indexed meets. -/
theorem isBaer_iInf {ι : Sort*} {f : ι → L} (hf : ∀ i, IsBaer (f i)) : IsBaer (⨅ i, f i) :=
  fun c hc hle ↦ le_iInf fun i ↦ hf i c hc (hle.trans (iInf_le f i))

/-- Baer elements are closed under arbitrary set infima `sInf`. -/
theorem isBaer_sInf {S : Set L} (hS : ∀ x ∈ S, IsBaer x) : IsBaer (sInf S) :=
  fun c hc hle ↦ le_sInf fun x hx ↦ hS x hx c hc (hle.trans (sInf_le hx))

/-- Baer elements are closed under binary meets. -/
theorem isBaer_inf {a b : L} (ha : IsBaer a) (hb : IsBaer b) : IsBaer (a ⊓ b) :=
  fun c hc hle ↦ le_inf (ha c hc (hle.trans inf_le_left)) (hb c hc (hle.trans inf_le_right))

end BasicDefs

section QuantaleDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Proposition (lines 237--245): `x` is a Baer element iff for all compact `u, v`,
`ann u ≤ ann v` and `u ≤ x` imply `v ≤ x`. -/
theorem isBaer_iff_ann_le [IsCompactlyGenerated L] {x : L} :
    IsBaer x ↔ ∀ u v : L, IsCompactElement u → IsCompactElement v →
      ann u ≤ ann v → u ≤ x → v ≤ x := by
  constructor
  · intro hx u v hu _ huv hux
    exact (le_ann_ann v).trans ((ann_anti huv).trans (hx u hu hux))
  · intro h c hc hcx
    rw [le_iff_forall_isCompactElement]
    intro v hv hvc
    have hann : ann c ≤ ann v := by
      rw [← ann_ann_ann c]
      exact ann_anti hvc
    exact h c v hc hv hann hcx

/-- Proposition `\label{epbe}`(1): `b` is a Baer element iff for all compact `u, v`,
`ann u = ann v` and `u ≤ b` imply `v ≤ b`. -/
theorem isBaer_iff_ann_eq [IsCompactlyGenerated L] {b : L} :
    IsBaer b ↔ ∀ u v : L, IsCompactElement u → IsCompactElement v →
      ann u = ann v → u ≤ b → v ≤ b := by
  constructor
  · intro hb u v hu hv huv hub
    exact isBaer_iff_ann_le.mp hb u v hu hv huv.le hub
  · intro h c hc hcb
    rw [le_iff_forall_isCompactElement]
    intro v hv hvc
    have hcv : IsCompactElement (c ⊔ v) := hc.sup hv
    have hann_eq : ann c = ann (c ⊔ v) := by
      rw [ann_sup]
      apply le_antisymm _ inf_le_left
      refine le_inf le_rfl ?_
      rw [← ann_ann_ann c]
      exact ann_anti hvc
    exact le_sup_right.trans (h c (c ⊔ v) hc hcv hann_eq hcb)

/-- Proposition (lines 250--267): `d` is a Baer element iff
`d = sSup {x | ∃ c, IsCompactElement c ∧ c ≤ d ∧ x = ann (ann c)}`. -/
theorem isBaer_iff_eq_sSup_ann_ann [IsCompactlyGenerated L] {d : L} :
    IsBaer d ↔ d = sSup {x : L | ∃ c : L, IsCompactElement c ∧ c ≤ d ∧ x = ann (ann c)} := by
  constructor
  · intro hd
    apply le_antisymm
    · conv_lhs => rw [← sSup_compact_le_eq d]
      refine sSup_le ?_
      rintro c ⟨hc, hcd⟩
      exact (le_ann_ann c).trans (le_sSup ⟨c, hc, hcd, rfl⟩)
    · refine sSup_le ?_
      rintro _ ⟨c, hc, hcd, rfl⟩
      exact hd c hc hcd
  · intro heq c hc hcd
    rw [heq]
    exact le_sSup ⟨c, hc, hcd, rfl⟩

/-- Remark `\label{edbe}`: TFAE equivalence of the four characterizations of Baer elements. -/
theorem isBaer_tfae [IsCompactlyGenerated L] (b : L) :
    List.TFAE
      [IsBaer b,
       ∀ u v : L, IsCompactElement u → IsCompactElement v → ann u = ann v → u ≤ b → v ≤ b,
       ∀ u v : L, IsCompactElement u → IsCompactElement v → ann u ≤ ann v → u ≤ b → v ≤ b,
       b = sSup {x : L | ∃ c : L, IsCompactElement c ∧ c ≤ b ∧ x = ann (ann c)}] := by
  tfae_have 1 ↔ 2 := isBaer_iff_ann_eq
  tfae_have 1 ↔ 3 := isBaer_iff_ann_le
  tfae_have 1 ↔ 4 := isBaer_iff_eq_sSup_ann_ann
  tfae_finish

/-- Helper: if `x` is compact, `a` is Baer, `x ≤ a`, and `ann x ≤ ann y`, then `y ≤ a`. -/
lemma IsBaer.le_of_ann_le_of_compact {a x y : L} (ha : IsBaer a) (hx : IsCompactElement x)
    (hxy : ann x ≤ ann y) (hxa : x ≤ a) : y ≤ a :=
  (le_ann_ann y).trans ((ann_anti hxy).trans (ha x hx hxa))

/-- Helper: if `a` is a Baer element, `u, v` are compact with `ann u ≤ ann v`, and `u * b ≤ a`,
then `v * b ≤ a` (writing `b` as the join of compact elements below it). -/
lemma IsBaer.mul_le_of_ann_le [IsCompactlyGeneratedMul L] {a u v b : L} (ha : IsBaer a)
    (hu : IsCompactElement u) (hv : IsCompactElement v) (huv : ann u ≤ ann v)
    (hub : u * b ≤ a) : v * b ≤ a := by
  conv_lhs => rw [← sSup_compact_le_eq b]
  rw [mul_sSup_distrib]
  refine iSup₂_le ?_
  rintro c ⟨hc, hcb⟩
  have huc : IsCompactElement (u * c) := IsCompactlyGeneratedMul.isCompactElement_mul hu hc
  have hvc : IsCompactElement (v * c) := IsCompactlyGeneratedMul.isCompactElement_mul hv hc
  have hann : ann (u * c) ≤ ann (v * c) := ann_mul_le_ann_mul huv c
  have huc_le : u * c ≤ a := (mul_le_mul_left' hcb u).trans hub
  exact isBaer_iff_ann_le.mp ha (u * c) (v * c) huc hvc hann huc_le

end QuantaleDefs

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Proposition `\label{epbe}`(5): `⊥` is a Baer element. -/
theorem isBaer_bot : IsBaer (⊥ : L) := by
  intro c _ hc
  rw [le_bot_iff.mp hc, ann_ann_bot]

/-- Proposition `\label{epbe}`(2): every Baer element in a reduced compactly generated
multiplicative lattice is a radical element (`b = radical b`). -/
theorem IsBaer.isRadical [IsReduced L] [IsCompactlyGeneratedMul L] {b : L} (hb : IsBaer b) :
    IsRadical b := by
  rw [isRadical_iff]
  apply le_antisymm (le_radical b)
  refine sSup_le ?_
  rintro c ⟨hc, n, hn, hcn⟩
  have hcpow : IsCompactElement (c ^ n) := isCompactElement_pow hc n
  have hann : ann (c ^ n) = ann c := ann_pow c hn
  have hle : ann (ann c) ≤ ann (ann (c ^ n)) := by rw [hann]
  exact (le_ann_ann c).trans (hle.trans (hb (c ^ n) hcpow hcn))

/-- Characterization of minimal primes over `a`: if `p` is minimal prime over `a`, then for
every compact element `u ≤ p`, there exists a compact element `t` not below `p` and `n > 0`
such that `t * u ^ n ≤ a`. -/
lemma IsMinimalPrimeOver.exists_compact_mul_pow_le [IsCompactlyGeneratedMul L] {a p u : L}
    (hp : IsMinimalPrimeOver a p) (hu : IsCompactElement u) (hup : u ≤ p) :
    ∃ t : L, IsCompactElement t ∧ ¬ t ≤ p ∧ ∃ n : ℕ, 0 < n ∧ t * u ^ n ≤ a := by
  by_contra hnone
  push Not at hnone
  let M : Set L :=
    {x : L | ∃ t : L, IsCompactElement t ∧ ¬ t ≤ p ∧ ∃ n : ℕ, x = t * u ^ n}
  have hM_mul : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ M := by
    rintro _ ⟨t₁, ht₁, ht₁p, n₁, rfl⟩ _ ⟨t₂, ht₂, ht₂p, n₂, rfl⟩
    refine ⟨t₁ * t₂, IsCompactlyGeneratedMul.isCompactElement_mul ht₁ ht₂, ?_, n₁ + n₂, ?_⟩
    · intro hle
      rcases hp.1.2 t₁ t₂ hle with h₁ | h₂
      · exact ht₁p h₁
      · exact ht₂p h₂
    · rw [pow_add]
      ac_rfl
  have hM_compact : ∀ x ∈ M, IsCompactElement x := by
    rintro _ ⟨t, ht, _, n, rfl⟩
    exact IsCompactlyGeneratedMul.isCompactElement_mul ht (isCompactElement_pow hu n)
  have hM_not_le : ∀ x ∈ M, ¬ x ≤ a := by
    rintro _ ⟨t, ht, htp, n, rfl⟩ hle
    cases n with
    | zero =>
      rw [pow_zero, mul_one] at hle
      exact htp (hle.trans hp.2.1)
    | succ k =>
      exact hnone t ht htp (k + 1) (Nat.succ_pos k) hle
  let S : Set L := {y : L | a ≤ y ∧ ∀ x ∈ M, ¬ x ≤ y}
  have haS : a ∈ S := ⟨le_rfl, hM_not_le⟩
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ z ∈ C, z ≤ ub := by
    intro C hCS hC y hy
    refine ⟨sSup C, ⟨(hCS hy).1.trans (le_sSup hy), ?_⟩, fun z hz ↦ le_sSup hz⟩
    intro x hxM hxsSup
    obtain ⟨w, hwC, hxw⟩ :=
      (isCompactElement_iff_le_of_directed_sSup_le _).mp (hM_compact x hxM) C ⟨y, hy⟩
        hC.directedOn hxsSup
    exact (hCS hwC).2 x hxM hxw
  obtain ⟨q, _, hqmax⟩ := zorn_le_nonempty₀ S hchain a haS
  have hqS : q ∈ S := hqmax.prop
  have hq_proper : IsProper q := by
    rw [isProper_iff, lt_top_iff_ne_top]
    rintro rfl
    have h1M : (⊤ : L) ∈ M :=
      ⟨⊤, IsCompactlyGeneratedMul.isCompactElement_top, hp.1.1.not_ge, 0, by simp⟩
    exact hqS.2 ⊤ h1M le_top
  have hq_prime : IsPrime q := by
    refine ⟨hq_proper, fun x₁ x₂ hx₁₂ ↦ ?_⟩
    by_contra hnot
    push Not at hnot
    have hx₁_not : x₁ ⊔ q ∉ S := fun h ↦
      hnot.1 ((hqmax.eq_of_le h le_sup_right) ▸ le_sup_left)
    have hx₂_not : x₂ ⊔ q ∉ S := fun h ↦
      hnot.2 ((hqmax.eq_of_le h le_sup_right) ▸ le_sup_left)
    obtain ⟨m₁, hm₁M, hm₁le⟩ : ∃ m ∈ M, m ≤ x₁ ⊔ q := by
      by_contra hall
      push Not at hall
      exact hx₁_not ⟨hqS.1.trans le_sup_right, hall⟩
    obtain ⟨m₂, hm₂M, hm₂le⟩ : ∃ m ∈ M, m ≤ x₂ ⊔ q := by
      by_contra hall
      push Not at hall
      exact hx₂_not ⟨hqS.1.trans le_sup_right, hall⟩
    have hm₁₂ : m₁ * m₂ ≤ q := by
      calc m₁ * m₂ ≤ (x₁ ⊔ q) * (x₂ ⊔ q) := mul_le_mul hm₁le hm₂le
        _ = (x₁ * x₂ ⊔ x₁ * q) ⊔ (q * x₂ ⊔ q * q) := by
          rw [Quantale.sup_mul_distrib, Quantale.mul_sup_distrib, Quantale.mul_sup_distrib]
        _ ≤ (q ⊔ q) ⊔ (q ⊔ q) :=
          sup_le_sup (sup_le_sup hx₁₂ (mul_le_right x₁ q))
            (sup_le_sup (mul_le_left q x₂) (mul_le_left q q))
        _ = q := by simp
    exact hqS.2 (m₁ * m₂) (hM_mul m₁ hm₁M m₂ hm₂M) hm₁₂
  have hqp : q ≤ p := by
    rw [le_iff_forall_isCompactElement]
    intro c hc hcq
    by_contra hncp
    have hcM : c ∈ M := ⟨c, hc, hncp, 0, by simp⟩
    exact hqS.2 c hcM hcq
  have hqp_eq : q = p := hp.2.2 q hq_prime hqS.1 hqp
  have huM : u ∈ M :=
    ⟨⊤, IsCompactlyGeneratedMul.isCompactElement_top, hp.1.1.not_ge, 1, by simp⟩
  exact hqS.2 u huM (hqp_eq ▸ hup)

/-- Proposition `\label{epbe}`(3): if `b` is a Baer element, then every minimal prime element
above `b` is also a Baer element. -/
theorem IsBaer.isMinimalPrimeOver_isBaer [IsReduced L] [IsCompactlyGeneratedMul L] {b p : L}
    (hb : IsBaer b) (hp : IsMinimalPrimeOver b p) : IsBaer p := by
  intro u hu hup
  obtain ⟨t, ht, htp, n, hn, htu⟩ := IsMinimalPrimeOver.exists_compact_mul_pow_le hp hu hup
  have htu_comp : IsCompactElement (t * u ^ n) :=
    IsCompactlyGeneratedMul.isCompactElement_mul ht (isCompactElement_pow hu n)
  have hann_le : ann (t * u ^ n) ≤ ann (t * ann (ann u)) := by
    rw [mul_comm t (u ^ n), mul_comm t (ann (ann u))]
    refine ann_mul_le_ann_mul ?_ t
    rw [ann_pow u hn, ann_ann_ann]
  have htu_ann : t * ann (ann u) ≤ b := hb.le_of_ann_le_of_compact htu_comp hann_le htu
  rcases hp.1.2 t (ann (ann u)) (htu_ann.trans hp.2.1) with ht_le | hann_le_p
  · exact absurd ht_le htp
  · exact hann_le_p

/-- Proposition `\label{epbe}`(4): every Baer element is the meet of all prime Baer elements
above it. -/
theorem IsBaer.eq_sInf_prime_baer [IsReduced L] [IsCompactlyGeneratedMul L] {b : L}
    (hb : IsBaer b) :
    b = sInf {p : L | IsPrime p ∧ IsBaer p ∧ b ≤ p} := by
  apply le_antisymm
  · exact le_sInf fun _ ⟨_, _, hbp⟩ ↦ hbp
  · have hrad : radical b = b := hb.isRadical.symm
    conv_rhs => rw [← hrad, radical_eq_sInf_isMinimalPrimeOver]
    refine sInf_le_sInf ?_
    rintro p hp
    exact ⟨hp.1, hb.isMinimalPrimeOver_isBaer hp, hp.2.1⟩

end DefAndEquiv

/-! ### Comaximal Meets, Finite Products, and Residuals -/

section ComaximalAndProducts

section BMultiplicativeDef

variable {L : Type*} [CommMonoid L] [CompleteLattice L]

/-- Definition of a *$B$-multiplicative lattice*: `(c⊥⊥)^2 = c⊥⊥` for all compact `c`. -/
def IsBMultiplicative (M : Type*) [CommMonoid M] [CompleteLattice M] : Prop :=
  ∀ c : M, IsCompactElement c → ann (ann c) * ann (ann c) = ann (ann c)

/-- Unfolding equation for `IsBMultiplicative`. -/
lemma isBMultiplicative_def :
    IsBMultiplicative L = (∀ c : L, IsCompactElement c → ann (ann c) * ann (ann c) = ann (ann c)) :=
  rfl

@[simp, grind =]
lemma isBMultiplicative_iff :
    IsBMultiplicative L ↔ ∀ c : L, IsCompactElement c → ann (ann c) * ann (ann c) = ann (ann c) :=
  Iff.rfl

end BMultiplicativeDef

section QuantaleResiduals

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Proposition `\label{rpb}`(2): for every element `a`, `ann a` is a Baer element. -/
theorem isBaer_ann (a : L) : IsBaer (ann a) := by
  intro v _ hv
  have hle : ann (ann v) ≤ ann (ann (ann a)) := ann_ann_mono hv
  rwa [ann_ann_ann] at hle

/-- Proposition `\label{rpb}`(1): if `a` is a Baer element, then `residual a b` is a Baer element
for every `b ∈ L`. -/
theorem IsBaer.residual [IsCompactlyGeneratedMul L] {a : L} (ha : IsBaer a) (b : L) :
    IsBaer (residual a b) := by
  rw [isBaer_iff_ann_le]
  intro u v hu hv huv hu_res
  rw [le_residual_iff] at hu_res ⊢
  exact ha.mul_le_of_ann_le hu hv huv hu_res

/-- Proposition `\label{rpb}`(3): compound residual/meet/join expressions involving Baer elements
remain Baer elements. -/
theorem isBaer_residual_examples [IsCompactlyGeneratedMul L] {ι κ : Type*}
    {a : L} (ha : IsBaer a) (b c : L)
    (A : ι → L) (hA : ∀ i, IsBaer (A i)) (B : κ → L) :
    IsBaer (residual (residual a b) c) ∧
    IsBaer (residual a (b * c)) ∧
    IsBaer (residual (residual a c) b) ∧
    IsBaer (residual (⨅ i, A i) b) ∧
    IsBaer (⨅ i, residual (A i) b) ∧
    IsBaer (residual a (⨆ j, B j)) ∧
    IsBaer (⨅ j, residual a (B j)) :=
  ⟨(ha.residual b).residual c,
   ha.residual (b * c),
   (ha.residual c).residual b,
   (isBaer_iInf hA).residual b,
   isBaer_iInf fun i ↦ (hA i).residual b,
   ha.residual (⨆ j, B j),
   isBaer_iInf fun j ↦ ha.residual (B j)⟩

end QuantaleResiduals

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Proposition `\label{mibe}`: if $\{a_i\}_{i \in s}$ is a finite family of pairwise comaximal
elements ($a_i \vee a_j = \top$ for $i \neq j$) whose meet $\bigwedge_{i \in s} a_i$ is a Baer
element, then each $a_i$ ($i \in s$) is a Baer element. -/
theorem isBaer_of_isBaer_iInf_coprime [IsCompactlyGeneratedMul L] {ι : Type*} (s : Finset ι)
    (a : ι → L) (hcoprime : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ⊔ a j = ⊤)
    (hmeet : IsBaer (⨅ i ∈ s, a i)) : ∀ i ∈ s, IsBaer (a i) := by
  classical
  intro j hj
  rw [isBaer_iff_ann_le]
  intro u v hu hv huv huj
  let t : Finset ι := s.erase j
  let krest : L := ⨅ k ∈ t, a k
  have hsup : a j ⊔ krest = ⊤ :=
    sup_biInf_eq_top t fun k hk ↦
      hcoprime j hj k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm
  have hv_split : v * a j ⊔ v * krest = v := by
    rw [← Quantale.mul_sup_distrib, hsup, mul_top]
  have hinf_le : v * krest ≤ a j := by
    have hmeet_le : u * krest ≤ ⨅ i ∈ s, a i := by
      rw [le_iInf₂_iff]
      intro k hk
      by_cases hkj : k = j
      · subst hkj
        exact (mul_le_left u krest).trans huj
      · have hkt : k ∈ t := Finset.mem_erase.mpr ⟨hkj, hk⟩
        exact (mul_le_right u krest).trans (iInf₂_le k hkt)
    exact (hmeet.mul_le_of_ann_le hu hv huv hmeet_le).trans (iInf₂_le j hj)
  rw [← hv_split]
  exact sup_le (mul_le_right v (a j)) hinf_le

/-- Theorem `\label{cup}`: in a reduced compactly generated multiplicative lattice (with products
of compact elements compact), the product of any two Baer elements is a Baer element if and only
if `L` is $B$-multiplicative ($c^{\perp\perp} c^{\perp\perp} = c^{\perp\perp}$ for all compact
$c \in L$). -/
theorem isBaer_mul_iff_isBMultiplicative [IsReduced L] [IsCompactlyGeneratedMul L] :
    (∀ a b : L, IsBaer a → IsBaer b → IsBaer (a * b)) ↔ IsBMultiplicative L := by
  constructor
  · intro hmul c hc
    have hc_baer : IsBaer (ann (ann c)) := isBaer_ann (ann c)
    have hsq_baer : IsBaer (ann (ann c) * ann (ann c)) :=
      hmul (ann (ann c)) (ann (ann c)) hc_baer hc_baer
    have hcc_comp : IsCompactElement (c * c) := IsCompactlyGeneratedMul.isCompactElement_mul hc hc
    have hcc_le : c * c ≤ ann (ann c) * ann (ann c) :=
      mul_le_mul (le_ann_ann c) (le_ann_ann c)
    have hle1 : ann (ann c) ≤ ann (ann c) * ann (ann c) := by
      calc ann (ann c) = ann (ann c) ⊓ ann (ann c) := (inf_idem (ann (ann c))).symm
        _ = ann (ann (c * c)) := ann_ann_mul_eq_inf c c
        _ ≤ ann (ann c) * ann (ann c) := hsq_baer (c * c) hcc_comp hcc_le
    exact le_antisymm (mul_le_left _ _) hle1
  · intro hB a b ha hb c hc hcab
    have hca : c ≤ a := hcab.trans (mul_le_left a b)
    have hcb : c ≤ b := hcab.trans (mul_le_right a b)
    calc ann (ann c) = ann (ann c) * ann (ann c) := (hB c hc).symm
      _ ≤ a * b := mul_le_mul (ha c hc hca) (hb c hc hcb)

end ComaximalAndProducts

/-! ### Strong Homomorphisms and Contraction of Baer Elements -/

section StrongHom

/-- A multiplicative lattice homomorphism `φ : L → M` is *strong* if it is injective, sends
compact elements to compact elements, and commutes with annihilators of compact elements:
`φ (ann c) = ann (φ c)` for every compact `c`. -/
def IsStrongHom {L M : Type*} [CommMonoid L] [CompleteLattice L]
    [CommMonoid M] [CompleteLattice M] (φ : MulLatticeHom L M) : Prop :=
  Function.Injective φ ∧
  (∀ c : L, IsCompactElement c → IsCompactElement (φ c)) ∧
  (∀ c : L, IsCompactElement c → φ (ann c) = ann (φ c))

lemma isStrongHom_def {L M : Type*} [CommMonoid L] [CompleteLattice L]
    [CommMonoid M] [CompleteLattice M] (φ : MulLatticeHom L M) :
    IsStrongHom φ =
      (Function.Injective φ ∧
      (∀ c : L, IsCompactElement c → IsCompactElement (φ c)) ∧
      (∀ c : L, IsCompactElement c → φ (ann c) = ann (φ c))) := rfl

@[simp, grind =]
lemma isStrongHom_iff {L M : Type*} [CommMonoid L] [CompleteLattice L]
    [CommMonoid M] [CompleteLattice M] {φ : MulLatticeHom L M} :
    IsStrongHom φ ↔
      Function.Injective φ ∧
      (∀ c : L, IsCompactElement c → IsCompactElement (φ c)) ∧
      (∀ c : L, IsCompactElement c → φ (ann c) = ann (φ c)) := Iff.rfl

/-- Theorem `\label{bep1}`: if `φ : L → M` is a strong homomorphism and `φ x` is a Baer element
in `M`, then `x` is a Baer element in `L`. -/
theorem isBaer_of_map_isBaer {L M : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]
    [IsCompactlyGenerated L] [CommMonoid M] [CompleteLattice M] [IsQuantale M]
    [IsCompactlyGenerated M] {φ : MulLatticeHom L M} (hφ : IsStrongHom φ) {x : L}
    (hx : IsBaer (φ x)) : IsBaer x := by
  rw [isBaer_iff_ann_eq]
  intro c d hc hd hcd hcx
  have hc' : IsCompactElement (φ c) := hφ.2.1 c hc
  have hd' : IsCompactElement (φ d) := hφ.2.1 d hd
  have hann' : ann (φ c) = ann (φ d) := by
    rw [← hφ.2.2 c hc, ← hφ.2.2 d hd, hcd]
  have hle' : φ c ≤ φ x := φ.monotone hcx
  have hd_le' : φ d ≤ φ x := isBaer_iff_ann_eq.mp hx (φ c) (φ d) hc' hd' hann' hle'
  have hsup : φ (d ⊔ x) = φ x := by
    rw [φ.map_sup, sup_eq_right.mpr hd_le']
  have hdx : d ⊔ x = x := hφ.1 hsup
  exact le_sup_left.trans hdx.le

/-- Concrete Example (lines 346--358): the unique embedding `φ : OfFrame Bool → OfFrame (Fin 3)`
sending `⊥ ↦ 0` and `⊤ ↦ 2` is strong but not surjective (hence not an isomorphism). -/
def twoToThreeHom : MulLatticeHom (OfFrame Bool) (OfFrame (Fin 3)) where
  toFun b := if b.of then ⟨2⟩ else ⟨0⟩
  map_sup' a b := by
    cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b <;> rfl
  map_inf' a b := by
    cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b <;> rfl
  map_mul' a b := by
    cases a with | mk a => cases b with | mk b =>
    cases a <;> cases b <;> rfl

lemma isStrongHom_twoToThreeHom : IsStrongHom twoToThreeHom := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a⟩ ⟨b⟩ hab
    cases a <;> cases b
    · rfl
    · exact absurd (congrArg OfFrame.of hab) (by decide)
    · exact absurd (congrArg OfFrame.of hab) (by decide)
    · rfl
  · intro c _
    have : Finite (OfFrame (Fin 3)) := Finite.of_equiv (Fin 3) OfFrame.equiv.symm
    have : WellFoundedGT (OfFrame (Fin 3)) := Finite.to_wellFoundedGT
    exact IsCompactElement.of_wellFoundedGT _
  · rintro ⟨a⟩ _
    cases a
    · change twoToThreeHom (ann (⊥ : OfFrame Bool)) = ann (twoToThreeHom (⊥ : OfFrame Bool))
      rw [ann_bot]
      change twoToThreeHom (⊤ : OfFrame Bool) = ann (⊥ : OfFrame (Fin 3))
      rw [ann_bot]
      rfl
    · change twoToThreeHom (ann (⊤ : OfFrame Bool)) = ann (twoToThreeHom (⊤ : OfFrame Bool))
      rw [ann_top]
      change twoToThreeHom (⊥ : OfFrame Bool) = ann (⊤ : OfFrame (Fin 3))
      rw [ann_top]
      rfl

lemma not_surjective_twoToThreeHom : ¬ Function.Surjective twoToThreeHom := by
  intro h
  obtain ⟨⟨a⟩, ha⟩ := h ⟨1⟩
  cases a <;> exact absurd (congrArg OfFrame.of ha) (by decide)

end StrongHom

/-! ### $z$-Elements, Semisimplicity, Domains, and Prime/Maximal Relations -/

section ZElementsAndDomains

section OrderZElements

variable {L : Type*} [CompleteLattice L]

/-- The set $\mathcal{M}_a = \{m \in \mathfrak{M}(L) \mid a \le m\}$ of maximal elements above
`a`. -/
def maxAbove (a : L) : Set L := {m : L | IsMaximal m ∧ a ≤ m}

lemma maxAbove_def (a : L) : maxAbove a = {m : L | IsMaximal m ∧ a ≤ m} := rfl

@[simp, grind =]
lemma mem_maxAbove_iff {a m : L} : m ∈ maxAbove a ↔ IsMaximal m ∧ a ≤ m := Iff.rfl

/-- The meet $\mathsf{m}_a = \bigwedge \mathcal{M}_a$ of all maximal elements above `a`. -/
def maxInf (a : L) : L := sInf (maxAbove a)

lemma maxInf_def (a : L) : maxInf a = sInf (maxAbove a) := rfl

lemma maxInf_bot : maxInf (⊥ : L) = jacobsonRadical L := by
  rw [maxInf_def, jacobsonRadical_def]
  congr 1
  ext m
  simp

lemma maxInf_anti {a b : L} (h : a ≤ b) : maxInf a ≤ maxInf b := by
  refine sInf_le_sInf ?_
  rintro m ⟨hm, hbm⟩
  exact ⟨hm, h.trans hbm⟩

lemma le_maxInf (a : L) : a ≤ maxInf a :=
  le_sInf fun _ ⟨_, ham⟩ ↦ ham

/-- An element `x` in `L` is a *$z$-element* if whenever `maxAbove a = maxAbove b` and `b ≤ x`,
we have `a ≤ x`. -/
def IsZElement (x : L) : Prop :=
  ∀ a b : L, maxAbove a = maxAbove b → b ≤ x → a ≤ x

lemma isZElement_def (x : L) :
    IsZElement x = (∀ a b : L, maxAbove a = maxAbove b → b ≤ x → a ≤ x) := rfl

@[simp, grind =]
lemma isZElement_iff {x : L} :
    IsZElement x ↔ ∀ a b : L, maxAbove a = maxAbove b → b ≤ x → a ≤ x := Iff.rfl

/-- An element `x` in `L` is a *compact $z$-element* if whenever `a, b` are compact elements with
`maxAbove a = maxAbove b` and `b ≤ x`, we have `a ≤ x`. -/
def IsCompactZElement (x : L) : Prop :=
  ∀ a b : L, IsCompactElement a → IsCompactElement b → maxAbove a = maxAbove b → b ≤ x → a ≤ x

lemma isCompactZElement_def (x : L) :
    IsCompactZElement x =
      (∀ a b : L, IsCompactElement a → IsCompactElement b →
        maxAbove a = maxAbove b → b ≤ x → a ≤ x) := rfl

@[simp, grind =]
lemma isCompactZElement_iff {x : L} :
    IsCompactZElement x ↔
      ∀ a b : L, IsCompactElement a → IsCompactElement b →
        maxAbove a = maxAbove b → b ≤ x → a ≤ x := Iff.rfl

/-- Remark (lines 376--386): TFAE equivalence of the three characterizations of $z$-elements. -/
theorem isZElement_tfae (x : L) :
    List.TFAE
      [IsZElement x,
       ∀ a b : L, maxAbove b ⊆ maxAbove a → b ≤ x → a ≤ x,
       ∀ a b : L, maxInf b ≤ maxInf a → a ≤ x → b ≤ x] := by
  tfae_have 1 → 2 := by
    intro hx a b hsub hbx
    have heq : maxAbove (a ⊔ b) = maxAbove b := by
      ext m
      simp only [mem_maxAbove_iff, sup_le_iff]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hsub h).2, h.2⟩⟩
    exact le_sup_left.trans (hx (a ⊔ b) b heq hbx)
  tfae_have 2 → 3 := by
    intro h a b hminf hax
    have hsub : maxAbove a ⊆ maxAbove b := fun m hm ↦
      ⟨hm.1, (le_maxInf b).trans (hminf.trans (sInf_le hm))⟩
    exact h b a hsub hax
  tfae_have 3 → 1 := by
    intro h a b heq hbx
    have hminf : maxInf a ≤ maxInf b := by rw [maxInf_def, maxInf_def, heq]
    exact h b a hminf hbx
  tfae_finish

/-- Compact-element analogue of Remark (lines 376--386): TFAE equivalence for compact
$z$-elements. -/
theorem isCompactZElement_tfae (x : L) :
    List.TFAE
      [IsCompactZElement x,
       ∀ a b : L, IsCompactElement a → IsCompactElement b →
         maxAbove b ⊆ maxAbove a → b ≤ x → a ≤ x,
       ∀ a b : L, IsCompactElement a → IsCompactElement b →
         maxInf b ≤ maxInf a → a ≤ x → b ≤ x] := by
  tfae_have 1 → 2 := by
    intro hx a b ha hb hsub hbx
    have heq : maxAbove (a ⊔ b) = maxAbove b := by
      ext m
      simp only [mem_maxAbove_iff, sup_le_iff]
      exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hsub h).2, h.2⟩⟩
    exact le_sup_left.trans (hx (a ⊔ b) b (ha.sup hb) hb heq hbx)
  tfae_have 2 → 3 := by
    intro h a b ha hb hminf hax
    have hsub : maxAbove a ⊆ maxAbove b := fun m hm ↦
      ⟨hm.1, (le_maxInf b).trans (hminf.trans (sInf_le hm))⟩
    exact h b a hb ha hsub hax
  tfae_have 3 → 1 := by
    intro h a b ha hb heq hbx
    have hminf : maxInf a ≤ maxInf b := by rw [maxInf_def, maxInf_def, heq]
    exact h b a hb ha hminf hbx
  tfae_finish

end OrderZElements

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Lemma 2.6 of Manjarekar--Chavan (2019): for all `a, b ∈ L`,
`maxInf (a * b) = maxInf a ⊓ maxInf b`. -/
lemma maxInf_mul_eq_inf (a b : L) : maxInf (a * b) = maxInf a ⊓ maxInf b := by
  apply le_antisymm
  · exact le_inf (maxInf_anti (mul_le_left a b)) (maxInf_anti (mul_le_right a b))
  · refine le_sInf ?_
    rintro m ⟨hm, habm⟩
    have hm_prime : IsPrime m := hm.isPrime
    rcases hm_prime.2 a b habm with ha | hb
    · exact inf_le_left.trans (sInf_le ⟨hm, ha⟩)
    · exact inf_le_right.trans (sInf_le ⟨hm, hb⟩)

/-- Helper: in a semisimple multiplicative lattice, `maxInf b ≤ maxInf a` implies
`ann a ≤ ann b`. -/
lemma ann_le_of_maxInf_le_of_isSemisimple [IsCompactlyGenerated L] (hss : IsSemisimple L)
    {a b : L} (hminf : maxInf b ≤ maxInf a) : ann a ≤ ann b := by
  rw [le_iff_forall_isCompactElement]
  intro d _ hda
  rw [le_ann_iff] at hda ⊢
  have hdb_le : maxInf (d * b) ≤ ⊥ := by
    calc maxInf (d * b) = maxInf d ⊓ maxInf b := maxInf_mul_eq_inf d b
      _ ≤ maxInf d ⊓ maxInf a := inf_le_inf_left _ hminf
      _ = maxInf (d * a) := (maxInf_mul_eq_inf d a).symm
      _ = maxInf ⊥ := by rw [hda]
      _ = jacobsonRadical L := maxInf_bot
      _ = ⊥ := hss
  exact le_bot_iff.mp ((le_maxInf (d * b)).trans hdb_le)

/-- Sharp form of Theorem `\label{beiz}` (lines 390--402): in a compactly generated
multiplicative lattice, every Baer element is a compact $z$-element if and only if `L` is
semisimple. (For the full uncompactified `IsZElement`, `IsSemisimple L` is necessary via `⊥`
and sufficient when every element is compact, e.g., finite lattices; see `Counterexamples.lean`
and `README.md#formalization-notes` for a semisimple coherent algebraic frame where a non-compact
Baer element fails
`IsZElement`.) -/
theorem forall_isBaer_imp_isCompactZElement_iff_isSemisimple [IsCompactlyGenerated L] :
    (∀ x : L, IsBaer x → IsCompactZElement x) ↔ IsSemisimple L := by
  constructor
  · intro h
    have hbot : IsCompactZElement (⊥ : L) := h ⊥ isBaer_bot
    rw [isSemisimple_iff, jacobsonRadical_def]
    apply le_bot_iff.mp
    rw [le_iff_forall_isCompactElement]
    intro c hc hcj
    have heq : maxAbove c = maxAbove (⊥ : L) := by
      ext m
      simp only [mem_maxAbove_iff, bot_le, and_true]
      exact ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, hcj.trans (sInf_le hm)⟩⟩
    exact hbot c ⊥ hc IsCompactElement.bot heq le_rfl
  · intro hss x hx
    refine ((isCompactZElement_tfae x).out 1 3).mpr fun a b ha _ hminf hax ↦ ?_
    have hann_ab : ann a ≤ ann b := ann_le_of_maxInf_le_of_isSemisimple hss hminf
    exact (le_ann_ann b).trans ((ann_anti hann_ab).trans (hx a ha hax))

/-- Necessity direction of Theorem `\label{beiz}` (for uncompactified `IsZElement`): if every
Baer element is a $z$-element, then `L` is semisimple. -/
theorem isSemisimple_of_forall_isBaer_imp_isZElement :
    (∀ x : L, IsBaer x → IsZElement x) → IsSemisimple L := by
  intro h
  have hbot : IsZElement (⊥ : L) := h ⊥ isBaer_bot
  rw [isSemisimple_iff, jacobsonRadical_def]
  apply le_bot_iff.mp
  have heq : maxAbove (sInf {m : L | IsMaximal m}) = maxAbove (⊥ : L) := by
    ext m
    simp only [mem_maxAbove_iff, bot_le, and_true]
    exact ⟨fun hm ↦ hm.1, fun hm ↦ ⟨hm, sInf_le hm⟩⟩
  exact hbot (sInf {m : L | IsMaximal m}) ⊥ heq le_rfl

/-- Sufficiency direction of Theorem `\label{beiz}` when every element is compact (in
particular for finite lattices): if `L` is semisimple and all elements are compact, then every
Baer element is a $z$-element. -/
theorem IsBaer.isZElement_of_isSemisimple_of_all_compact [IsCompactlyGenerated L]
    (hcomp : ∀ a : L, IsCompactElement a) (hss : IsSemisimple L) {x : L} (hx : IsBaer x) :
    IsZElement x := by
  refine ((isZElement_tfae x).out 1 3).mpr fun a b hminf hax ↦ ?_
  have hann_ab : ann a ≤ ann b := ann_le_of_maxInf_le_of_isSemisimple hss hminf
  exact (le_ann_ann b).trans ((ann_anti hann_ab).trans (hx a (hcomp a) hax))

/-- Sharp Corollary (lines 404--406): in a semisimple algebraic frame `F` (`OfFrame F` with
`IsCompactlyGenerated F` and `IsSemisimple (OfFrame F)`), every Baer element (`d`-element) is
a compact $z$-element. (See `README.md#formalization-notes` and `Counterexamples.lean` showing that
semisimplicity
cannot be omitted even on a finite frame `Fin 3`, and compactness of `z`-element test arguments
cannot be dropped even on a semisimple coherent frame.) -/
theorem algebraicFrame_baer_imp_isCompactZElement_of_isSemisimple {F : Type*} [Order.Frame F]
    [IsCompactlyGenerated F] (hss : IsSemisimple (OfFrame F)) {x : OfFrame F} (hx : IsBaer x) :
    IsCompactZElement x := by
  have : IsCompactlyGenerated (OfFrame F) :=
    ⟨fun a ↦ by
      obtain ⟨s, hs, hlub⟩ := IsCompactlyGenerated.exists_isLUB a.of
      refine ⟨OfFrame.toOfFrame '' s, ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        rw [isCompactElement_iff_le_of_directed_sSup_le]
        intro t htne htdir htle
        have hle' : y ≤ sSup (OfFrame.of '' t) := by
          rw [← OfFrame.of_sSup]
          exact htle
        have hdir' : DirectedOn (· ≤ ·) (OfFrame.of '' t) := by
          rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
          obtain ⟨w, hw, huw, hvw⟩ := htdir u hu v hv
          exact ⟨w.of, ⟨w, hw, rfl⟩, huw, hvw⟩
        obtain ⟨z, hz, hyz⟩ :=
          (isCompactElement_iff_le_of_directed_sSup_le y).mp (hs y hy)
            (OfFrame.of '' t) (htne.image _) hdir' hle'
        rcases hz with ⟨w, hwt, rfl⟩
        exact ⟨w, hwt, hyz⟩
      · exact ⟨by rintro _ ⟨y, hy, rfl⟩; exact hlub.1 hy,
          fun b hb ↦ hlub.2 fun y hy ↦ hb ⟨y, hy, rfl⟩⟩⟩
  exact forall_isBaer_imp_isCompactZElement_iff_isSemisimple.mpr hss x hx

/-- Sharp Theorem `\label{cdbe}` (lines 414--421): in a compactly generated multiplicative
lattice, `L` is a domain if and only if `⊥` and `⊤` are the only Baer elements of `L`
(equivalently, `L` has no proper nonzero Baer element). Note that `⊤` is always a Baer element
(`isBaer_top`), whereas the paper writes "no non-zero Baer element" (see
`README.md#formalization-notes`). -/
theorem isDomain_iff_baer_eq_bot_or_top [IsCompactlyGenerated L] :
    IsDomain L ↔ ∀ a : L, IsBaer a → a = ⊥ ∨ a = ⊤ := by
  constructor
  · intro hdom a ha
    by_cases hzero : a = ⊥
    · exact Or.inl hzero
    · right
      have hne : ∃ c : L, IsCompactElement c ∧ c ≤ a ∧ c ≠ ⊥ := by
        by_contra hall
        push Not at hall
        have hale : a ≤ ⊥ := by
          rw [← sSup_compact_le_eq a]
          exact sSup_le fun c ⟨hc, hca⟩ ↦ (hall c hc hca).le
        exact hzero (le_bot_iff.mp hale)
      obtain ⟨c, hc, hca, hcne⟩ := hne
      have hann : ann (ann c) = ⊤ := hdom.ann_ann_eq_top hcne
      exact top_unique (hann ▸ ha c hc hca)
  · intro h
    rw [isDomain_iff]
    intro x y hxy
    by_cases hy : y = ⊥
    · exact Or.inr hy
    · left
      have hyann : y ≤ ann x := le_ann_iff.mpr (by rw [mul_comm]; exact hxy)
      rcases h (ann x) (isBaer_ann x) with hann_bot | hann_top
      · rw [hann_bot] at hyann
        exact absurd (le_bot_iff.mp hyann) hy
      · have hmul : ⊤ * x = ⊥ := by rw [← hann_top]; exact ann_mul_self x
        rwa [top_mul] at hmul

/-- Equivalent "no proper nonzero Baer element" formulation of Theorem `\label{cdbe}`. -/
theorem isDomain_iff_no_proper_nonzero_baer [IsCompactlyGenerated L] :
    IsDomain L ↔ ∀ a : L, IsProper a → IsBaer a → a = ⊥ := by
  rw [isDomain_iff_baer_eq_bot_or_top]
  constructor
  · intro h a ha hba
    exact (h a hba).resolve_right ha.ne
  · intro h a hba
    by_cases ha : IsProper a
    · exact Or.inl (h a ha hba)
    · rw [isProper_iff, lt_top_iff_ne_top, not_ne_iff] at ha
      exact Or.inr ha

/-- Helper for Proposition `\label{pmb}`(1)--(2): if `p` is prime, `¬ x ≤ p`, and `x ⊓ p`
is a Baer element, then `p` is a Baer element. -/
lemma isBaer_prime_of_not_le_of_isBaer_inf [IsCompactlyGeneratedMul L] {x p : L}
    (hp : IsPrime p) (hxp_nle : ¬ x ≤ p) (hxp : IsBaer (x ⊓ p)) : IsBaer p := by
  rw [isBaer_iff_ann_le]
  intro u v hu hv huv hup
  have hcomp : ∃ y : L, IsCompactElement y ∧ y ≤ x ∧ ¬ y ≤ p := by
    by_contra hall
    push Not at hall
    apply hxp_nle
    rw [← sSup_compact_le_eq x]
    exact sSup_le fun y ⟨hy, hyx⟩ ↦ hall y hy hyx
  obtain ⟨y, hy_comp, hyx, hyp⟩ := hcomp
  have huy_comp : IsCompactElement (u * y) :=
    IsCompactlyGeneratedMul.isCompactElement_mul hu hy_comp
  have hvy_comp : IsCompactElement (v * y) :=
    IsCompactlyGeneratedMul.isCompactElement_mul hv hy_comp
  have hann_le : ann (u * y) ≤ ann (v * y) := ann_mul_le_ann_mul huv y
  have huy_le : u * y ≤ x ⊓ p := le_inf ((mul_le_right u y).trans hyx) ((mul_le_left u y).trans hup)
  have hvy_le : v * y ≤ x ⊓ p :=
    isBaer_iff_ann_le.mp hxp (u * y) (v * y) huy_comp hvy_comp hann_le huy_le
  rcases hp.2 v y (hvy_le.trans inf_le_right) with hv_p | hy_p
  · exact hv_p
  · exact absurd hy_p hyp

/-- Proposition `\label{pmb}`(1): if `x ∈ L`, `p` is prime, and `x ⊓ p` is a Baer element,
then either `x` is a Baer element or `p` is a Baer element. -/
theorem isBaer_or_isBaer_of_inf_prime [IsCompactlyGeneratedMul L] {x p : L}
    (hp : IsPrime p) (hxp : IsBaer (x ⊓ p)) : IsBaer x ∨ IsBaer p := by
  by_cases hle : x ≤ p
  · left
    rwa [inf_eq_left.mpr hle] at hxp
  · right
    exact isBaer_prime_of_not_le_of_isBaer_inf hp hle hxp

/-- Proposition `\label{pmb}`(2): if `p` and `q` are incomparable prime elements (`¬ p ≤ q` and
`¬ q ≤ p`) and `p ⊓ q` is a Baer element, then both `p` and `q` are Baer elements. -/
theorem isBaer_and_isBaer_of_incomparable_primes [IsCompactlyGeneratedMul L] {p q : L}
    (hp : IsPrime p) (hq : IsPrime q) (hpq : ¬ p ≤ q) (hqp : ¬ q ≤ p)
    (hinf : IsBaer (p ⊓ q)) : IsBaer p ∧ IsBaer q :=
  ⟨isBaer_prime_of_not_le_of_isBaer_inf hp hqp (inf_comm p q ▸ hinf),
   isBaer_prime_of_not_le_of_isBaer_inf hq hpq hinf⟩

/-- Proposition `\label{pmb}`(3): if `x ∈ L`, `m` is maximal with `¬ x ≤ m`, and `x ⊓ m` is a
Baer element, then both `x` and `m` are Baer elements. -/
theorem isBaer_and_isBaer_of_not_le_maximal [IsCompactlyGeneratedMul L] {x m : L}
    (hm : IsMaximal m) (hxm : ¬ x ≤ m) (hinf : IsBaer (x ⊓ m)) : IsBaer x ∧ IsBaer m := by
  have hsup : x ⊔ m = ⊤ := hm.sup_eq_top_of_not_le hxm
  let f : Fin 2 → L := fun i ↦ if i = 0 then x else m
  have hcoprime : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
      ∀ j ∈ (Finset.univ : Finset (Fin 2)), i ≠ j → f i ⊔ f j = ⊤ := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hsup
    · rw [sup_comm]; exact hsup
    · exact absurd rfl hij
  have hmeet : IsBaer (⨅ i ∈ (Finset.univ : Finset (Fin 2)), f i) := by
    have heq : (⨅ i ∈ (Finset.univ : Finset (Fin 2)), f i) = x ⊓ m := by
      apply le_antisymm
      · exact le_inf (iInf₂_le (0 : Fin 2) (Finset.mem_univ 0))
          (iInf₂_le (1 : Fin 2) (Finset.mem_univ 1))
      · refine le_iInf₂ fun i _ ↦ ?_
        fin_cases i
        · exact inf_le_left
        · exact inf_le_right
    rwa [heq]
  have hall := isBaer_of_isBaer_iInf_coprime Finset.univ f hcoprime hmeet
  exact ⟨hall 0 (Finset.mem_univ 0), hall 1 (Finset.mem_univ 1)⟩

/-- Proposition `\label{pmb}`(4): if `p` is a prime element in `L`, then either `p` is a Baer
element or every maximal Baer element below `p` is a prime Baer element (and such a maximal Baer
element below `p` exists). -/
theorem isBaer_or_maximal_baer_below_isPrime [IsReduced L] [IsCompactlyGeneratedMul L] {p : L}
    (hp : IsPrime p) :
    IsBaer p ∨
      ((∃ m : L, Maximal (fun x ↦ IsBaer x ∧ x ≤ p) m) ∧
        ∀ m : L, Maximal (fun x ↦ IsBaer x ∧ x ≤ p) m → IsPrime m ∧ IsBaer m) := by
  by_cases hpb : IsBaer p
  · exact Or.inl hpb
  · right
    let S : Set L := {x : L | IsBaer x ∧ x ≤ p}
    have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∀ y ∈ C, ∃ ub ∈ S, ∀ z ∈ C, z ≤ ub := by
      intro C hCS hC y hy
      refine ⟨sSup C, ⟨fun c hc hcsup ↦ ?_, sSup_le fun z hz ↦ (hCS hz).2⟩,
        fun z hz ↦ le_sSup hz⟩
      obtain ⟨z, hzC, hcz⟩ :=
        (isCompactElement_iff_le_of_directed_sSup_le _).mp hc C ⟨y, hy⟩ hC.directedOn hcsup
      exact ((hCS hzC).1 c hc hcz).trans (le_sSup hzC)
    refine ⟨?_, fun m hmmax ↦ ?_⟩
    · obtain ⟨m, _, hmmax⟩ := zorn_le_nonempty₀ S hchain ⊥ ⟨isBaer_bot, bot_le⟩
      exact ⟨m, hmmax⟩
    · obtain ⟨q, hqmin, hqp⟩ := exists_isMinimalPrimeOver_le hp hmmax.prop.2
      have hq_baer : IsBaer q := hmmax.prop.1.isMinimalPrimeOver_isBaer hqmin
      have hm_eq_q : m = q := hmmax.eq_of_le ⟨hq_baer, hqp⟩ hqmin.2.1
      exact ⟨hm_eq_q ▸ hqmin.1, hmmax.prop.1⟩

end ZElementsAndDomains

end Papers.arxiv_2405_11665
