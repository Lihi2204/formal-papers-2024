module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhuolun Li, Srijoni Majumdar, Evangelos
   Pournaras, "Send Message to the Future? Blockchain-based Time Machines for Decentralized
   Reveal of Locked Information", arXiv:2401.05947, https://arxiv.org/abs/2401.05947. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finset.Image
import Mathlib.Data.ZMod.Basic

/-!
# Symbolic Security Analysis (Dolev–Yao / Tamarin Model): Lemmas 6.1–6.3

This module formalizes the symbolic security model and message-secrecy proofs of Section 6.2
("Message Secrecy Before Decryption", `main.tex:343-378`) of Li, Majumdar, and Pournaras
(`arXiv:2401.05947`).

In the paper, Lemma 6.1 verifies secrecy for `n = 3` secret holders in
the Tamarin Prover (a Dolev–Yao symbolic model over Diffie–Hellman exponentiation, bilinear
pairings, XOR, and threshold Lagrange reconstruction), Lemma 6.2
extends secrecy against external adversaries to any number of secret holders `n`, and Lemma 6.3
proves secrecy of the symmetric key `k` against any
coalition of `t - 1` malicious secret holders when `n ≥ 3` and `t > n / 2`.

We model the symbolic equational algebra genuinely over Mathlib structures:
- Group exponents live in the multivariate polynomial ring
  `ExpPoly n := MvPolynomial (ScalarVar n) ℤ` over fresh secret indeterminates `r` (`none`) and
  `sk_1, ..., sk_n` (`some i`), equipping the adversary with full group multiplication, inversion,
  scalar ring operations, exponentiation in `G₁`, `G₂`, `G_T`, and bilinear pairing
  `e(g₁^p, g₂^q) = g_T^{p·q}`.
- Payloads live in the free `ZMod 2`-module `PayloadTerm n := PayloadAtom n →₀ ZMod 2`,
  capturing the full AC-UN equational theory of XOR (`⊕`), bidirectional conversion between `G₁`
  elements and payload share values, and threshold-`t` Lagrange interpolation across any `t`
  distinct polynomial points `P(0) = k`, `P(1) = s_1, ..., P(t-1) = s_{t-1}`, `P(t), ..., P(n)`.

## Main definitions

- `Papers.arxiv_2401_05947.ScalarVar`, `ExpPoly`, `rExp`, `skExp`, `shareExp`: symbolic
  exponents for `r`, `sk_i`, and `r · sk_i`.
- `Papers.arxiv_2401_05947.PayloadAtom`, `PayloadTerm`, `secretKeyTerm`, `sharePayload`,
  `polyPointTerm`, `alphaTerm`: symbolic XOR payload terms for `k`, `s_i`, `P(i)`, and
  `α_i = P(i) ⊕ s_i`.
- `Papers.arxiv_2401_05947.SymTerm`, `Derivable`: the 11-rule Dolev–Yao adversary deduction
  relation.
- `Papers.arxiv_2401_05947.externalKnowledge`, `coalitionKnowledge`, `revealedKnowledge`:
  initial adversary knowledge sets for external adversaries, malicious-holder coalitions `C`, and
  honest threshold reveal sets `S`.
- `Papers.arxiv_2401_05947.dropLastExp`, `dropLastPayload`, `dropLastTerm`: holder-elimination
  homomorphism mapping `(n + 1)`-holder terms into `n`-holder terms (`main.tex:366`).

## Main results

- `Papers.arxiv_2401_05947.coalition_derivable_own_share`, `derivable_polyPoint_of_share`,
  `threshold_revealed_derivable_secretKey`, `symbolic_pairing_verification_eq`: non-vacuity and
  completeness of honest protocol execution inside `Derivable`.
- `Papers.arxiv_2401_05947.lemma_6_1_tamarin_three_holders`: formalization of Lemma 6.1
  (`\label{lemma: tamarin}`, `main.tex:348-355`).
- `Papers.arxiv_2401_05947.lemma_6_2_holder_reduction_step` and
  `lemma_6_2_any_external_adversary`: formalization of Lemma 6.2
  (`\label{lemma: any_external}`, `main.tex:359-367`).
- `Papers.arxiv_2401_05947.lemma_6_3_adversarial_secret_holders`: formalization of Lemma 6.3
  (`\label{lemma: adversarial_secret_holders}`, `main.tex:371-378`).
-/

public section

namespace Papers.arxiv_2401_05947

/-! ### Symbolic exponent, payload, and term algebras -/

/-- Fresh secret scalar variables for a system with `n` secret holders: `none` denotes the
client's random exponent `r`, and `some i` denotes holder `i`'s secret key `sk_i`. -/
abbrev ScalarVar (n : ℕ) : Type := Option (Fin n)

/-- Exponent polynomials over `ℤ` in the fresh secret scalars `r` and `sk_1, ..., sk_n`. -/
abbrev ExpPoly (n : ℕ) : Type := MvPolynomial (ScalarVar n) ℤ

/-- Symbolic client randomness `r`. -/
@[expose] noncomputable def rExp {n : ℕ} : ExpPoly n :=
  MvPolynomial.X none

/-- Symbolic secret key `sk_i` of holder `i`. -/
@[expose] noncomputable def skExp {n : ℕ} (i : Fin n) : ExpPoly n :=
  MvPolynomial.X (some i)

/-- Symbolic Diffie–Hellman secret share exponent `r · sk_i` of holder `i`. -/
@[expose] noncomputable def shareExp {n : ℕ} (i : Fin n) : ExpPoly n :=
  rExp * skExp i

/-- Monomial representation of `shareExp i`. -/
private theorem shareExp_eq_monomial {n : ℕ} (i : Fin n) :
    shareExp i =
      MvPolynomial.monomial (Finsupp.single none 1 + Finsupp.single (some i) 1) (1 : ℤ) := by
  simp only [shareExp, rExp, skExp, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

/-- Distinct holders have distinct share exponents `r · sk_i`. -/
theorem shareExp_injective {n : ℕ} : Function.Injective (shareExp (n := n)) := by
  intro i j hij
  rw [shareExp_eq_monomial, shareExp_eq_monomial, MvPolynomial.monomial_eq_monomial_iff] at hij
  rcases hij with ⟨hsum, _⟩ | ⟨h1, _⟩
  · have hs : Finsupp.single (some i : ScalarVar n) (1 : ℕ) = Finsupp.single (some j) 1 :=
      add_left_cancel hsum
    by_contra hne
    have hval := DFunLike.congr_fun hs (some i)
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne
      (show (some i : ScalarVar n) ≠ some j from fun h ↦ hne (Option.some_injective _ h))]
      at hval
    exact one_ne_zero hval
  · exact absurd h1 one_ne_zero

/-- Atomic payload terms in the symbolic XOR algebra: the symmetric key `k`, any `G₁` group
element viewed as a share/key value, and polynomial evaluations `P(i)` for masked holders. -/
inductive PayloadAtom (n : ℕ) : Type
  /-- The client's symmetric encryption key `k = P(0)`. -/
  | secretKey
  /-- A `G₁` group element `g₁^p` embedded into the payload domain. -/
  | groupElem (p : ExpPoly n)
  /-- The polynomial evaluation `P(i)` for holder `i` (masked by `s_i` when `t ≤ i + 1`). -/
  | polyEval (i : Fin n)

/-- Symbolic XOR terms as formal `ZMod 2`-linear combinations of `PayloadAtom n`, realizing the
exact AC-UN equational theory of XOR (`⊕` is `+`, with `x + x = 0`). -/
abbrev PayloadTerm (n : ℕ) : Type := PayloadAtom n →₀ ZMod 2

/-- Symbolic payload term for the symmetric key `k = P(0)`. -/
noncomputable def secretKeyTerm {n : ℕ} : PayloadTerm n :=
  Finsupp.single .secretKey 1

/-- Symbolic payload term for holder `i`'s secret share `s_i = g₁^{r · sk_i}`. -/
noncomputable def sharePayload {n : ℕ} (i : Fin n) : PayloadTerm n :=
  Finsupp.single (.groupElem (shareExp i)) 1

/-- Symbolic payload term for the polynomial evaluation `P(x)` on `x : Option (Fin n)`:
`none ↦ k`, `some i ↦ s_i` when `i.1 + 1 < t`, and `some i ↦ P(i)` when `t ≤ i.1 + 1`
(`main.tex:293, 316, 327`). -/
noncomputable def polyPointTerm {n : ℕ} (t : ℕ) : Option (Fin n) → PayloadTerm n
  | none => secretKeyTerm
  | some i => if i.1 + 1 < t then sharePayload i else Finsupp.single (.polyEval i) 1

/-- Symbolic published ciphertext `α_i = P(i) ⊕ s_i` for holder `i` (`main.tex:293, 317`). -/
noncomputable def alphaTerm {n : ℕ} (t : ℕ) (i : Fin n) : PayloadTerm n :=
  polyPointTerm t (some i) + sharePayload i

/-- XORing `alphaTerm t i` with `sharePayload i` recovers `polyPointTerm t (some i)`. -/
theorem alphaTerm_add_sharePayload {n : ℕ} (t : ℕ) (i : Fin n) :
    alphaTerm t i + sharePayload i = polyPointTerm t (some i) := by
  ext a
  simp only [alphaTerm, sharePayload, Finsupp.add_apply, add_assoc]
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  rw [htwo, add_zero]

/-- Symbolic messages exchanged or derived in the protocol across scalars, `G₁`, `G₂`, `G_T`,
and XOR payloads. -/
inductive SymTerm (n : ℕ) : Type
  /-- A scalar exponent polynomial in `ℤ[r, sk_1, ..., sk_n]`. -/
  | scalar (p : ExpPoly n)
  /-- An element `g₁^p ∈ G₁`. -/
  | g1 (p : ExpPoly n)
  /-- An element `g₂^p ∈ G₂`. -/
  | g2 (p : ExpPoly n)
  /-- An element `g_T^p ∈ G_T`. -/
  | gT (p : ExpPoly n)
  /-- An XOR payload term. -/
  | payload (v : PayloadTerm n)

/-! ### Dolev–Yao adversary deduction system -/

/-- The symbolic Dolev–Yao adversary deduction relation `Derivable n t K u`: term `u` can be
derived from initial knowledge `K` using scalar ring operations, group operations and
exponentiation in `G₁`, `G₂`, `G_T`, bilinear pairing `e : G₁ × G₂ → G_T`, XOR (`+` over `ZMod 2`),
bidirectional `G₁ ↔ Payload` conversion, and threshold-`t` Lagrange interpolation. -/
inductive Derivable (n t : ℕ) (K : Set (SymTerm n)) : SymTerm n → Prop
  /-- Any term present in the adversary's initial knowledge `K` is derivable. -/
  | mem {u : SymTerm n} (hu : u ∈ K) : Derivable n t K u
  /-- Any integer constant scalar is publicly derivable. -/
  | scalar_const (c : ℤ) : Derivable n t K (.scalar (MvPolynomial.C c))
  /-- Scalars are closed under addition. -/
  | scalar_add {p q : ExpPoly n} (hp : Derivable n t K (.scalar p))
      (hq : Derivable n t K (.scalar q)) : Derivable n t K (.scalar (p + q))
  /-- Scalars are closed under negation. -/
  | scalar_neg {p : ExpPoly n} (hp : Derivable n t K (.scalar p)) :
      Derivable n t K (.scalar (-p))
  /-- Scalars are closed under multiplication. -/
  | scalar_mul {p q : ExpPoly n} (hp : Derivable n t K (.scalar p))
      (hq : Derivable n t K (.scalar q)) : Derivable n t K (.scalar (p * q))
  /-- The identity of `G₁` is publicly derivable. -/
  | g1_zero : Derivable n t K (.g1 0)
  /-- `G₁` is closed under the group operation (`g₁^p · g₁^q = g₁^{p+q}`). -/
  | g1_add {p q : ExpPoly n} (hp : Derivable n t K (.g1 p))
      (hq : Derivable n t K (.g1 q)) : Derivable n t K (.g1 (p + q))
  /-- `G₁` is closed under group inversion (`(g₁^p)⁻¹ = g₁^{-p}`). -/
  | g1_neg {p : ExpPoly n} (hp : Derivable n t K (.g1 p)) : Derivable n t K (.g1 (-p))
  /-- `G₁` is closed under exponentiation by any derivable scalar (`(g₁^p)^e = g₁^{p·e}`). -/
  | g1_smul {p e : ExpPoly n} (hp : Derivable n t K (.g1 p))
      (he : Derivable n t K (.scalar e)) : Derivable n t K (.g1 (p * e))
  /-- The identity of `G₂` is publicly derivable. -/
  | g2_zero : Derivable n t K (.g2 0)
  /-- `G₂` is closed under the group operation. -/
  | g2_add {p q : ExpPoly n} (hp : Derivable n t K (.g2 p))
      (hq : Derivable n t K (.g2 q)) : Derivable n t K (.g2 (p + q))
  /-- `G₂` is closed under group inversion. -/
  | g2_neg {p : ExpPoly n} (hp : Derivable n t K (.g2 p)) : Derivable n t K (.g2 (-p))
  /-- `G₂` is closed under exponentiation by any derivable scalar. -/
  | g2_smul {p e : ExpPoly n} (hp : Derivable n t K (.g2 p))
      (he : Derivable n t K (.scalar e)) : Derivable n t K (.g2 (p * e))
  /-- The identity of `G_T` is publicly derivable. -/
  | gT_zero : Derivable n t K (.gT 0)
  /-- `G_T` is closed under the group operation. -/
  | gT_add {p q : ExpPoly n} (hp : Derivable n t K (.gT p))
      (hq : Derivable n t K (.gT q)) : Derivable n t K (.gT (p + q))
  /-- `G_T` is closed under group inversion. -/
  | gT_neg {p : ExpPoly n} (hp : Derivable n t K (.gT p)) : Derivable n t K (.gT (-p))
  /-- `G_T` is closed under exponentiation by any derivable scalar. -/
  | gT_smul {p e : ExpPoly n} (hp : Derivable n t K (.gT p))
      (he : Derivable n t K (.scalar e)) : Derivable n t K (.gT (p * e))
  /-- Bilinear pairing: from `g₁^p ∈ G₁` and `g₂^q ∈ G₂`, derive `e(g₁^p, g₂^q) = g_T^{p·q}`. -/
  | pair {p q : ExpPoly n} (hp : Derivable n t K (.g1 p))
      (hq : Derivable n t K (.g2 q)) : Derivable n t K (.gT (p * q))
  /-- The zero payload is publicly derivable. -/
  | payload_zero : Derivable n t K (.payload 0)
  /-- Payloads are closed under XOR (`+` in `PayloadTerm n`). -/
  | payload_xor {u v : PayloadTerm n} (hu : Derivable n t K (.payload u))
      (hv : Derivable n t K (.payload v)) : Derivable n t K (.payload (u + v))
  /-- Any derivable `G₁` element can be embedded into the payload domain. -/
  | g1_to_payload {p : ExpPoly n} (hp : Derivable n t K (.g1 p)) :
      Derivable n t K (.payload (Finsupp.single (.groupElem p) 1))
  /-- Any unmasked singleton `G₁` payload recovers the underlying `G₁` element. -/
  | payload_to_g1 {p : ExpPoly n}
      (hp : Derivable n t K (.payload (Finsupp.single (.groupElem p) 1))) :
      Derivable n t K (.g1 p)
  /-- Threshold-`t` Lagrange interpolation: from `t` distinct polynomial evaluations `P(x)`
  (`x ∈ S`, `t ≤ S.card`), any evaluation `P(y)` (including `k = P(0)`) is derivable. -/
  | lagrange {S : Finset (Option (Fin n))} (hS : t ≤ S.card)
      (hpts : ∀ x ∈ S, Derivable n t K (.payload (polyPointTerm t x))) (y : Option (Fin n)) :
      Derivable n t K (.payload (polyPointTerm t y))

/-- Monotonicity of Dolev–Yao derivability with respect to initial knowledge sets. -/
theorem derivable_mono {n t : ℕ} {K₁ K₂ : Set (SymTerm n)} (hK : K₁ ⊆ K₂) {u : SymTerm n}
    (hu : Derivable n t K₁ u) : Derivable n t K₂ u := by
  induction hu with
  | mem h => exact .mem (hK h)
  | scalar_const c => exact .scalar_const c
  | scalar_add _ _ ih₁ ih₂ => exact .scalar_add ih₁ ih₂
  | scalar_neg _ ih => exact .scalar_neg ih
  | scalar_mul _ _ ih₁ ih₂ => exact .scalar_mul ih₁ ih₂
  | g1_zero => exact .g1_zero
  | g1_add _ _ ih₁ ih₂ => exact .g1_add ih₁ ih₂
  | g1_neg _ ih => exact .g1_neg ih
  | g1_smul _ _ ih₁ ih₂ => exact .g1_smul ih₁ ih₂
  | g2_zero => exact .g2_zero
  | g2_add _ _ ih₁ ih₂ => exact .g2_add ih₁ ih₂
  | g2_neg _ ih => exact .g2_neg ih
  | g2_smul _ _ ih₁ ih₂ => exact .g2_smul ih₁ ih₂
  | gT_zero => exact .gT_zero
  | gT_add _ _ ih₁ ih₂ => exact .gT_add ih₁ ih₂
  | gT_neg _ ih => exact .gT_neg ih
  | gT_smul _ _ ih₁ ih₂ => exact .gT_smul ih₁ ih₂
  | pair _ _ ih₁ ih₂ => exact .pair ih₁ ih₂
  | payload_zero => exact .payload_zero
  | payload_xor _ _ ih₁ ih₂ => exact .payload_xor ih₁ ih₂
  | g1_to_payload _ ih => exact .g1_to_payload ih
  | payload_to_g1 _ ih => exact .payload_to_g1 ih
  | lagrange hS _ y ih => exact .lagrange hS ih y

/-! ### Protocol knowledge sets -/

/-- Public knowledge available to an external adversary before any holder reveals its share
(`main.tex:349, 366, 377`): `(g₁, g₂, g₁^r, g₂^r, pk_1, ..., pk_n, α_t, ..., α_n)`. -/
noncomputable def externalKnowledge (n t : ℕ) : Set (SymTerm n) :=
  {.g1 1, .g2 1, .g1 rExp, .g2 rExp} ∪
    (Set.range fun i : Fin n ↦ SymTerm.g1 (skExp i)) ∪
    {u | ∃ i : Fin n, t ≤ i.1 + 1 ∧ u = .payload (alphaTerm t i)}

/-- Knowledge available to a coalition `C` of malicious secret holders (`main.tex:377`): all
public knowledge plus their own secret keys `{sk_c | c ∈ C}`. -/
noncomputable def coalitionKnowledge (n t : ℕ) (C : Finset (Fin n)) : Set (SymTerm n) :=
  externalKnowledge n t ∪ {u | ∃ c ∈ C, u = .scalar (skExp c)}

/-- Public knowledge after the holders in `S` have published their secret shares `s_i`
(`main.tex:325-327`). -/
noncomputable def revealedKnowledge (n t : ℕ) (S : Finset (Fin n)) : Set (SymTerm n) :=
  externalKnowledge n t ∪ {u | ∃ i ∈ S, u = .g1 (shareExp i)}

/-- For an empty coalition `C = ∅`, `coalitionKnowledge` coincides with `externalKnowledge`. -/
theorem coalitionKnowledge_empty (n t : ℕ) :
    coalitionKnowledge n t ∅ = externalKnowledge n t := by
  ext u
  simp [coalitionKnowledge]

/-- Membership of `g₁^r` in `externalKnowledge`. -/
theorem mem_externalKnowledge_g1_r (n t : ℕ) :
    SymTerm.g1 rExp ∈ externalKnowledge n t := by
  simp [externalKnowledge]

/-- Membership of `g₂^r` in `externalKnowledge`. -/
theorem mem_externalKnowledge_g2_r (n t : ℕ) :
    SymTerm.g2 rExp ∈ externalKnowledge n t := by
  simp [externalKnowledge]

/-- Membership of `g₂` in `externalKnowledge`. -/
theorem mem_externalKnowledge_g2_one (n t : ℕ) :
    SymTerm.g2 1 ∈ externalKnowledge n t := by
  simp [externalKnowledge]

/-- Membership of `pk_i = g₁^{sk_i}` in `externalKnowledge`. -/
theorem mem_externalKnowledge_pk {n : ℕ} (t : ℕ) (i : Fin n) :
    SymTerm.g1 (skExp i) ∈ externalKnowledge n t := by
  left
  right
  exact ⟨i, rfl⟩

/-- Membership of `α_i` (`t ≤ i.1 + 1`) in `externalKnowledge`. -/
theorem mem_externalKnowledge_alpha {n : ℕ} {t : ℕ} {i : Fin n} (hi : t ≤ i.1 + 1) :
    SymTerm.payload (alphaTerm t i) ∈ externalKnowledge n t := by
  right
  exact ⟨i, hi, rfl⟩

/-! ### Completeness and non-vacuity of honest protocol execution in `Derivable` -/

/-- A holder `c ∈ C` knowing its own secret key `sk_c` can derive its share `s_c = g₁^{r · sk_c}`
inside `Derivable` (`main.tex:324`). -/
theorem coalition_derivable_own_share {n t : ℕ} {C : Finset (Fin n)} {c : Fin n} (hc : c ∈ C) :
    Derivable n t (coalitionKnowledge n t C) (.g1 (shareExp c)) := by
  have hr : Derivable n t (coalitionKnowledge n t C) (.g1 rExp) :=
    .mem (Or.inl (mem_externalKnowledge_g1_r n t))
  have hsk : Derivable n t (coalitionKnowledge n t C) (.scalar (skExp c)) :=
    .mem (Or.inr ⟨c, hc, rfl⟩)
  exact .g1_smul hr hsk

/-- Given a holder's share `s_i`, any party can derive the polynomial evaluation `P(i)` inside
`Derivable` (directly for `i.1 + 1 < t`, or via `α_i ⊕ s_i` for `t ≤ i.1 + 1`, `main.tex:327`). -/
theorem derivable_polyPoint_of_share {n t : ℕ} {K : Set (SymTerm n)}
    (hpub : externalKnowledge n t ⊆ K) (i : Fin n)
    (hs : Derivable n t K (.g1 (shareExp i))) :
    Derivable n t K (.payload (polyPointTerm t (some i))) := by
  by_cases hi : i.1 + 1 < t
  · have hp : polyPointTerm t (some i) = sharePayload i := by
      simp [polyPointTerm, hi]
    rw [hp]
    exact .g1_to_payload hs
  · have hge : t ≤ i.1 + 1 := Nat.le_of_not_lt hi
    have hα : Derivable n t K (.payload (alphaTerm t i)) :=
      .mem (hpub (mem_externalKnowledge_alpha hge))
    have hsp : Derivable n t K (.payload (sharePayload i)) := .g1_to_payload hs
    have hxor := Derivable.payload_xor hα hsp
    rwa [alphaTerm_add_sharePayload] at hxor

/-- **Completeness of threshold reconstruction in `Derivable`** (`main.tex:327`): once any `t`
holders `S` (`t ≤ S.card`) reveal their shares `s_i`, any party can derive the secret key
`k = P(0)` inside `Derivable`. -/
theorem threshold_revealed_derivable_secretKey {n t : ℕ} {S : Finset (Fin n)} (hS : t ≤ S.card) :
    Derivable n t (revealedKnowledge n t S) (.payload secretKeyTerm) := by
  have hcard : t ≤ (S.image some).card := by
    rwa [Finset.card_image_of_injective S (Option.some_injective _)]
  have hpts : ∀ x ∈ S.image some,
      Derivable n t (revealedKnowledge n t S) (.payload (polyPointTerm t x)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact derivable_polyPoint_of_share Set.subset_union_left i (.mem (Or.inr ⟨i, hi, rfl⟩))
  exact .lagrange hcard hpts none

/-- **Symbolic pairing verification identity** (`main.tex:291, 326`): pairing `pk_i` with `g₂^r`
produces the exact same target-group term `g_T^{r · sk_i}` as pairing `s_i` with `g₂`. -/
theorem symbolic_pairing_verification_eq {n t : ℕ} (i : Fin n) :
    Derivable n t (externalKnowledge n t) (.gT (skExp i * rExp)) ∧
      SymTerm.gT (skExp i * rExp) = SymTerm.gT (shareExp i * 1) := by
  refine ⟨.pair (.mem (mem_externalKnowledge_pk t i)) (.mem (mem_externalKnowledge_g2_r n t)), ?_⟩
  rw [mul_one, shareExp, mul_comm]

/-! ### Soundness invariant and master secrecy theorem -/

/-- A scalar polynomial uses only secret keys belonging to coalition `C` (neither `r` nor any
honest holder's secret key `sk_h`, `h ∉ C`). -/
private def IsCoalitionScalar {n : ℕ} (C : Finset (Fin n)) (p : ExpPoly n) : Prop :=
  ∀ m ∈ p.support, m none = 0 ∧ ∀ h : Fin n, h ∉ C → m (some h) = 0

/-- A `G₁` exponent polynomial is safe with respect to coalition `C` when no monomial contains both
the client randomness `r` and an honest holder's secret key `sk_h` (`h ∉ C`). -/
private def IsSafeG1Exp {n : ℕ} (C : Finset (Fin n)) (p : ExpPoly n) : Prop :=
  ∀ m ∈ p.support, m none = 0 ∨ ∀ h : Fin n, h ∉ C → m (some h) = 0

/-- The secrecy invariant preserved by all 11 rules of `Derivable` under coalition `C`
(`C.card < t`):
- scalars satisfy `IsCoalitionScalar C`,
- `G₁` exponents satisfy `IsSafeG1Exp C`,
- `G₂` and `G_T` terms are unrestricted (pairing into `G_T` never leaks `G₁` or payload secrets),
- XOR payloads have zero coefficient on `secretKey`, pair every honest masked `polyEval i`
  (`i ∉ C`, `t ≤ i + 1`) identically with `groupElem (shareExp i)`, and have zero coefficient on
  all other unsafe `G₁` group elements. -/
private def Allowed {n : ℕ} (t : ℕ) (C : Finset (Fin n)) : SymTerm n → Prop
  | .scalar p => IsCoalitionScalar C p
  | .g1 p => IsSafeG1Exp C p
  | .g2 _ => True
  | .gT _ => True
  | .payload v =>
      v .secretKey = 0 ∧
      (∀ i : Fin n, i ∉ C → t ≤ i.1 + 1 → v (.polyEval i) = v (.groupElem (shareExp i))) ∧
      (∀ i : Fin n, i ∉ C → i.1 + 1 < t → v (.polyEval i) = 0) ∧
      (∀ p : ExpPoly n, ¬ IsSafeG1Exp C p →
        (∀ i : Fin n, i ∉ C → t ≤ i.1 + 1 → p ≠ shareExp i) → v (.groupElem p) = 0)

/-- An honest holder's share exponent `shareExp h = r · sk_h` (`h ∉ C`) is never safe. -/
private theorem not_isSafeG1Exp_shareExp {n : ℕ} {C : Finset (Fin n)} {h : Fin n} (hh : h ∉ C) :
    ¬ IsSafeG1Exp C (shareExp h) := by
  intro hsafe
  let m : ScalarVar n →₀ ℕ := Finsupp.single none 1 + Finsupp.single (some h) 1
  have hm : m ∈ (shareExp h).support := by
    rw [MvPolynomial.mem_support_iff, shareExp_eq_monomial, MvPolynomial.coeff_monomial]
    simp [m]
  rcases hsafe m hm with hr | hhon
  · simp [m] at hr
  · have hzero := hhon h hh
    simp [m] at hzero

private theorem isCoalitionScalar_C {n : ℕ} (C : Finset (Fin n)) (c : ℤ) :
    IsCoalitionScalar C (MvPolynomial.C c) := by
  intro m hm
  have hm0 : m = 0 := by
    by_contra hne
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
    simp [Ne.symm hne] at hm
  subst hm0
  simp

private theorem isCoalitionScalar_add {n : ℕ} {C : Finset (Fin n)} {p q : ExpPoly n}
    (hp : IsCoalitionScalar C p) (hq : IsCoalitionScalar C q) :
    IsCoalitionScalar C (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private theorem isCoalitionScalar_neg {n : ℕ} {C : Finset (Fin n)} {p : ExpPoly n}
    (hp : IsCoalitionScalar C p) : IsCoalitionScalar C (-p) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hp m hm

private theorem isCoalitionScalar_mul {n : ℕ} {C : Finset (Fin n)} {p q : ExpPoly n}
    (hp : IsCoalitionScalar C p) (hq : IsCoalitionScalar C q) :
    IsCoalitionScalar C (p * q) := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hm)
  obtain ⟨h1r, h1h⟩ := hp m₁ hm₁
  obtain ⟨h2r, h2h⟩ := hq m₂ hm₂
  refine ⟨by simp [h1r, h2r], fun h hh ↦ by simp [h1h h hh, h2h h hh]⟩

private theorem isSafeG1Exp_zero {n : ℕ} (C : Finset (Fin n)) : IsSafeG1Exp C 0 := by
  intro m hm
  simp at hm

private theorem isSafeG1Exp_one {n : ℕ} (C : Finset (Fin n)) : IsSafeG1Exp C 1 := by
  intro m hm
  have h1 : (1 : ExpPoly n) = MvPolynomial.C 1 := by simp
  rw [h1] at hm
  left
  exact (isCoalitionScalar_C C 1 m hm).1

private theorem isSafeG1Exp_rExp {n : ℕ} (C : Finset (Fin n)) : IsSafeG1Exp C rExp := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, rExp, MvPolynomial.coeff_X] at hm
  have hmeq : m = Finsupp.single none 1 := by
    by_contra hne
    simp [Ne.symm hne] at hm
  subst hmeq
  right
  intro h _
  simp

private theorem isSafeG1Exp_skExp {n : ℕ} (C : Finset (Fin n)) (i : Fin n) :
    IsSafeG1Exp C (skExp i) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, skExp, MvPolynomial.coeff_X] at hm
  have hmeq : m = Finsupp.single (some i) 1 := by
    by_contra hne
    simp [Ne.symm hne] at hm
  subst hmeq
  left
  simp

private theorem isCoalitionScalar_skExp {n : ℕ} {C : Finset (Fin n)} {c : Fin n} (hc : c ∈ C) :
    IsCoalitionScalar C (skExp c) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, skExp, MvPolynomial.coeff_X] at hm
  have hmeq : m = Finsupp.single (some c) 1 := by
    by_contra hne
    simp [Ne.symm hne] at hm
  subst hmeq
  refine ⟨by simp, fun h hh ↦ ?_⟩
  have hne : (some c : ScalarVar n) ≠ some h := fun heq ↦ hh (Option.some_injective _ heq ▸ hc)
  simp [hne]

private theorem isSafeG1Exp_add {n : ℕ} {C : Finset (Fin n)} {p q : ExpPoly n}
    (hp : IsSafeG1Exp C p) (hq : IsSafeG1Exp C q) : IsSafeG1Exp C (p + q) := by
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

private theorem isSafeG1Exp_neg {n : ℕ} {C : Finset (Fin n)} {p : ExpPoly n}
    (hp : IsSafeG1Exp C p) : IsSafeG1Exp C (-p) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hp m hm

private theorem isSafeG1Exp_mul_coalitionScalar {n : ℕ} {C : Finset (Fin n)} {p e : ExpPoly n}
    (hp : IsSafeG1Exp C p) (he : IsCoalitionScalar C e) : IsSafeG1Exp C (p * e) := by
  intro m hm
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p e hm)
  obtain ⟨h2r, h2h⟩ := he m₂ hm₂
  rcases hp m₁ hm₁ with h1r | h1h
  · left
    simp [h1r, h2r]
  · right
    intro h hh
    simp [h1h h hh, h2h h hh]

private theorem allowed_alphaTerm {n t : ℕ} (C : Finset (Fin n)) {i : Fin n} (hi : t ≤ i.1 + 1) :
    Allowed t C (.payload (alphaTerm t i)) := by
  have hpt : polyPointTerm t (some i) = Finsupp.single (.polyEval i) 1 := by
    simp [polyPointTerm, Nat.not_lt.mpr hi]
  have hα : alphaTerm t i =
      Finsupp.single (.polyEval i) 1 + Finsupp.single (.groupElem (shareExp i)) 1 := by
    rw [alphaTerm, hpt, sharePayload]
  rw [Allowed, hα]
  refine ⟨by simp, ?_, ?_, ?_⟩
  · intro j _ _
    by_cases hji : i = j
    · subst hji
      simp
    · have hne : shareExp i ≠ shareExp j := fun heq ↦ hji (shareExp_injective heq)
      simp [hji, hne]
  · intro j _ hjlt
    have hji : i ≠ j := fun heq ↦ by omega
    simp [hji]
  · intro p hunsafe hne
    have hpi : shareExp i ≠ p := by
      by_cases hiC : i ∈ C
      · intro heq
        subst heq
        exact hunsafe (by
          intro m hm
          rw [MvPolynomial.mem_support_iff, shareExp_eq_monomial, MvPolynomial.coeff_monomial]
            at hm
          have hmeq : m = Finsupp.single none 1 + Finsupp.single (some i) 1 := by
            by_contra hne'
            simp [Ne.symm hne'] at hm
          subst hmeq
          right
          intro h hh
          have hih : (some i : ScalarVar n) ≠ some h :=
            fun heq ↦ hh (Option.some_injective _ heq ▸ hiC)
          simp [hih])
      · exact (hne i hiC hi).symm
    simp [hpi]

/-- If `polyPointTerm t x` satisfies `Allowed t C`, then `x` must be `some c` for some `c ∈ C`. -/
private theorem allowed_polyPointTerm_mem_coalition {n t : ℕ} {C : Finset (Fin n)}
    {x : Option (Fin n)} (hx : Allowed t C (.payload (polyPointTerm t x))) :
    ∃ c ∈ C, x = some c := by
  cases x with
  | none =>
    have h0 := hx.1
    simp [polyPointTerm, secretKeyTerm] at h0
  | some i =>
    by_cases hiC : i ∈ C
    · exact ⟨i, hiC, rfl⟩
    · exfalso
      by_cases hilt : i.1 + 1 < t
      · have hpt : polyPointTerm t (some i) = Finsupp.single (.groupElem (shareExp i)) 1 := by
          simp [polyPointTerm, hilt, sharePayload]
        rw [hpt] at hx
        have hzero := hx.2.2.2 (shareExp i) (not_isSafeG1Exp_shareExp hiC) fun j _ hjge heq ↦ by
          have hji := shareExp_injective heq
          subst hji
          omega
        simp at hzero
      · have hige : t ≤ i.1 + 1 := Nat.le_of_not_lt hilt
        have hpt : polyPointTerm t (some i) = Finsupp.single (.polyEval i) 1 := by
          simp [polyPointTerm, hilt]
        rw [hpt] at hx
        have heq := hx.2.1 i hiC hige
        simp at heq

/-- **Master symbolic soundness invariant**: every term derivable by a coalition `C` of size
`C.card < t` from `coalitionKnowledge n t C` satisfies `Allowed t C`. -/
private theorem derivable_coalitionKnowledge_imp_allowed {n t : ℕ} {C : Finset (Fin n)}
    (hC : C.card < t) {u : SymTerm n} (hu : Derivable n t (coalitionKnowledge n t C) u) :
    Allowed t C u := by
  induction hu with
  | mem hmem =>
    rcases hmem with ((hcore | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨c, hc, rfl⟩
    · rcases hcore with rfl | rfl | rfl | rfl
      · exact isSafeG1Exp_one C
      · trivial
      · exact isSafeG1Exp_rExp C
      · trivial
    · exact isSafeG1Exp_skExp C i
    · exact allowed_alphaTerm C hi
    · exact isCoalitionScalar_skExp hc
  | scalar_const c => exact isCoalitionScalar_C C c
  | scalar_add _ _ ih₁ ih₂ => exact isCoalitionScalar_add ih₁ ih₂
  | scalar_neg _ ih => exact isCoalitionScalar_neg ih
  | scalar_mul _ _ ih₁ ih₂ => exact isCoalitionScalar_mul ih₁ ih₂
  | g1_zero => exact isSafeG1Exp_zero C
  | g1_add _ _ ih₁ ih₂ => exact isSafeG1Exp_add ih₁ ih₂
  | g1_neg _ ih => exact isSafeG1Exp_neg ih
  | g1_smul _ _ ih₁ ih₂ => exact isSafeG1Exp_mul_coalitionScalar ih₁ ih₂
  | g2_zero => trivial
  | g2_add _ _ _ _ => trivial
  | g2_neg _ _ => trivial
  | g2_smul _ _ _ _ => trivial
  | gT_zero => trivial
  | gT_add _ _ _ _ => trivial
  | gT_neg _ _ => trivial
  | gT_smul _ _ _ _ => trivial
  | pair _ _ _ _ => trivial
  | payload_zero =>
    refine ⟨rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | payload_xor _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ih₁.1, ih₂.1]
    · intro i hi hge
      simp [ih₁.2.1 i hi hge, ih₂.2.1 i hi hge]
    · intro i hi hlt
      simp [ih₁.2.2.1 i hi hlt, ih₂.2.2.1 i hi hlt]
    · intro p hp hne
      simp [ih₁.2.2.2 p hp hne, ih₂.2.2.2 p hp hne]
  | @g1_to_payload p _ ih =>
    refine ⟨by simp, ?_, ?_, ?_⟩
    · intro i hi _
      have hne : p ≠ shareExp i := fun heq ↦ not_isSafeG1Exp_shareExp hi (heq ▸ ih)
      simp [hne]
    · intro i _ _
      simp
    · intro q hq _
      have hne : p ≠ q := fun heq ↦ hq (heq ▸ ih)
      simp [hne]
  | @payload_to_g1 p _ ih =>
    by_contra hunsafe
    by_cases hex : ∃ i : Fin n, i ∉ C ∧ t ≤ i.1 + 1 ∧ p = shareExp i
    · obtain ⟨i, hi, hge, rfl⟩ := hex
      have heq := ih.2.1 i hi hge
      simp at heq
    · push Not at hex
      have hzero := ih.2.2.2 p hunsafe hex
      simp at hzero
  | @lagrange S hS _ _ ih =>
    have hsub : S ⊆ C.image some := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := allowed_polyPointTerm_mem_coalition (ih x hx)
      exact Finset.mem_image_of_mem some hc
    have hle : S.card ≤ C.card := by
      calc S.card ≤ (C.image some).card := Finset.card_le_card hsub
        _ = C.card := Finset.card_image_of_injective C (Option.some_injective _)
    omega

/-! ### Constructive holder-elimination homomorphism (Lemma 6.2 induction step) -/

/-- Forgetful ring homomorphism dropping the last holder's secret key `sk_{n}` (`last ↦ 0`),
matching the holder-elimination step of Lemma 6.2 (`main.tex:366`). -/
noncomputable def dropLastExp {n : ℕ} : ExpPoly (n + 1) →+* ExpPoly n :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦
    match v with
    | none => rExp
    | some i => if h : i.1 < n then skExp ⟨i.1, h⟩ else 0

/-- `dropLastExp` preserves `rExp`. -/
theorem dropLastExp_rExp {n : ℕ} : dropLastExp (n := n) rExp = rExp := by
  simp [dropLastExp, rExp]

/-- `dropLastExp` preserves `skExp i.castSucc` for every `i : Fin n`. -/
theorem dropLastExp_skExp_castSucc {n : ℕ} (i : Fin n) :
    dropLastExp (skExp i.castSucc) = skExp i := by
  simp [dropLastExp, skExp, i.2]

/-- `dropLastExp` kills the last holder's secret key `skExp (Fin.last n)`. -/
theorem dropLastExp_skExp_last {n : ℕ} :
    dropLastExp (skExp (Fin.last n)) = 0 := by
  simp [dropLastExp, skExp]

/-- `dropLastExp` preserves every earlier holder's share exponent `shareExp i.castSucc`. -/
theorem dropLastExp_shareExp_castSucc {n : ℕ} (i : Fin n) :
    dropLastExp (shareExp i.castSucc) = shareExp i := by
  simp [shareExp, dropLastExp_rExp, dropLastExp_skExp_castSucc]

/-- `dropLastExp` kills the last holder's share exponent `shareExp (Fin.last n)`. -/
theorem dropLastExp_shareExp_last {n : ℕ} :
    dropLastExp (shareExp (Fin.last n)) = 0 := by
  simp [shareExp, dropLastExp_skExp_last]

/-- Action of holder elimination on payload atoms, extended linearly over `ZMod 2` to
`dropLastPayload`. Maps `polyEval (Fin.last n)` to `groupElem 0` so that
`α_{n+1} = P(n+1) ⊕ s_{n+1}` maps to `0`. -/
private noncomputable def dropLastAtom {n : ℕ} : PayloadAtom (n + 1) → PayloadTerm n
  | .secretKey => secretKeyTerm
  | .groupElem p => Finsupp.single (.groupElem (dropLastExp p)) 1
  | .polyEval i =>
      if h : i.1 < n then Finsupp.single (.polyEval ⟨i.1, h⟩) 1
      else Finsupp.single (.groupElem 0) 1

/-- Additive holder-elimination map on XOR payloads (`PayloadTerm (n + 1) →+ PayloadTerm n`). -/
noncomputable def dropLastPayload {n : ℕ} : PayloadTerm (n + 1) →+ PayloadTerm n :=
  Finsupp.liftAddHom fun a ↦
    { toFun := fun z ↦ z • dropLastAtom a
      map_zero' := by simp
      map_add' := fun x y ↦ add_smul x y _ }

/-- Holder-elimination map on symbolic terms (`SymTerm (n + 1) → SymTerm n`). -/
noncomputable def dropLastTerm {n : ℕ} : SymTerm (n + 1) → SymTerm n
  | .scalar p => .scalar (dropLastExp p)
  | .g1 p => .g1 (dropLastExp p)
  | .g2 p => .g2 (dropLastExp p)
  | .gT p => .gT (dropLastExp p)
  | .payload v => .payload (dropLastPayload v)

private theorem dropLastPayload_single {n : ℕ} (a : PayloadAtom (n + 1)) :
    dropLastPayload (Finsupp.single a (1 : ZMod 2)) = dropLastAtom a := by
  simp [dropLastPayload]

private theorem dropLastPayload_alphaTerm_castSucc {n t : ℕ} (i : Fin n) (hi : t ≤ i.1 + 1) :
    dropLastPayload (alphaTerm t i.castSucc) = alphaTerm t i := by
  have hnotlt : ¬ i.1 + 1 < t := Nat.not_lt.mpr hi
  simp only [alphaTerm, polyPointTerm, hnotlt, ↓reduceIte, sharePayload, map_add,
    dropLastPayload_single, dropLastAtom, Fin.val_castSucc, i.2, ↓reduceDIte,
    dropLastExp_shareExp_castSucc]

private theorem dropLastPayload_alphaTerm_last {n t : ℕ} (hi : t ≤ n + 1) :
    dropLastPayload (alphaTerm t (Fin.last n)) = 0 := by
  have hnotlt : ¬ n + 1 < t := Nat.not_lt.mpr hi
  simp only [alphaTerm, polyPointTerm, Fin.val_last, hnotlt, ↓reduceIte, sharePayload, map_add,
    dropLastPayload_single, dropLastAtom, lt_self_iff_false, ↓reduceDIte,
    dropLastExp_shareExp_last]
  ext a
  simp only [Finsupp.add_apply, Finsupp.zero_apply]
  have htwo : ∀ z : ZMod 2, z + z = 0 := by decide
  exact htwo _

/-- **Constructive holder-elimination homomorphism for Lemma 6.2** (`main.tex:366`): for any
threshold `1 ≤ t` and any term `u` externally derivable in the `(n + 1)`-holder system,
`dropLastTerm u` is externally derivable in the `n`-holder system. -/
theorem derivable_dropLastTerm_external {n t : ℕ} (ht : 1 ≤ t) {u : SymTerm (n + 1)}
    (hu : Derivable (n + 1) t (externalKnowledge (n + 1) t) u) :
    Derivable n t (externalKnowledge n t) (dropLastTerm u) := by
  induction hu with
  | mem hmem =>
    rcases hmem with (hcore | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩
    · rcases hcore with rfl | rfl | rfl | rfl
      · exact .mem (by simp [dropLastTerm, externalKnowledge])
      · exact .mem (by simp [dropLastTerm, externalKnowledge])
      · simpa only [dropLastTerm, dropLastExp_rExp] using
          Derivable.mem (mem_externalKnowledge_g1_r n t)
      · simpa only [dropLastTerm, dropLastExp_rExp] using
          Derivable.mem (mem_externalKnowledge_g2_r n t)
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [dropLastTerm, dropLastExp_skExp_last]
        exact .g1_zero
      · simp only [dropLastTerm, dropLastExp_skExp_castSucc]
        exact .mem (mem_externalKnowledge_pk t j)
    · revert hi
      refine Fin.lastCases (fun hi ↦ ?_) (fun j hi ↦ ?_) i
      · simp only [Fin.val_last] at hi
        simp only [dropLastTerm, dropLastPayload_alphaTerm_last hi]
        exact .payload_zero
      · simp only [Fin.val_castSucc] at hi
        simp only [dropLastTerm, dropLastPayload_alphaTerm_castSucc j hi]
        exact .mem (mem_externalKnowledge_alpha hi)
  | scalar_const c =>
    simpa [dropLastTerm, dropLastExp] using Derivable.scalar_const c
  | scalar_add _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.scalar_add ih₁ ih₂
  | scalar_neg _ ih =>
    simpa [dropLastTerm] using Derivable.scalar_neg ih
  | scalar_mul _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.scalar_mul ih₁ ih₂
  | g1_zero =>
    simpa [dropLastTerm] using Derivable.g1_zero
  | g1_add _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.g1_add ih₁ ih₂
  | g1_neg _ ih =>
    simpa [dropLastTerm] using Derivable.g1_neg ih
  | g1_smul _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.g1_smul ih₁ ih₂
  | g2_zero =>
    simpa [dropLastTerm] using Derivable.g2_zero
  | g2_add _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.g2_add ih₁ ih₂
  | g2_neg _ ih =>
    simpa [dropLastTerm] using Derivable.g2_neg ih
  | g2_smul _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.g2_smul ih₁ ih₂
  | gT_zero =>
    simpa [dropLastTerm] using Derivable.gT_zero
  | gT_add _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.gT_add ih₁ ih₂
  | gT_neg _ ih =>
    simpa [dropLastTerm] using Derivable.gT_neg ih
  | gT_smul _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.gT_smul ih₁ ih₂
  | pair _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.pair ih₁ ih₂
  | payload_zero =>
    simpa [dropLastTerm] using Derivable.payload_zero
  | payload_xor _ _ ih₁ ih₂ =>
    simpa [dropLastTerm] using Derivable.payload_xor ih₁ ih₂
  | @g1_to_payload p _ ih =>
    simpa [dropLastTerm, dropLastPayload_single, dropLastAtom] using Derivable.g1_to_payload ih
  | @payload_to_g1 p _ ih =>
    simp only [dropLastTerm, dropLastPayload_single, dropLastAtom] at ih
    exact .payload_to_g1 ih
  | @lagrange S hS hpts _ _ =>
    exfalso
    have hpos : 0 < S.card := lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) hS
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hC : (∅ : Finset (Fin (n + 1))).card < t := by simpa using Nat.pos_of_ne_zero (by omega)
    have hpt := hpts x hx
    rw [← coalitionKnowledge_empty] at hpt
    obtain ⟨c, hc, _⟩ := allowed_polyPointTerm_mem_coalition
      (derivable_coalitionKnowledge_imp_allowed hC hpt)
    exact Finset.notMem_empty c hc

/-- **Inductive holder-elimination step for Lemma 6.2** (`main.tex:366`): any `(n + 1)`-holder
external derivation of an earlier holder's share `s_i` (`i : Fin n`) maps constructively via
`dropLastTerm` to an `n`-holder external derivation of `s_i`. -/
theorem lemma_6_2_holder_reduction_step {n t : ℕ} (ht : 1 ≤ t) (i : Fin n)
    (hderiv : Derivable (n + 1) t (externalKnowledge (n + 1) t) (.g1 (shareExp i.castSucc))) :
    Derivable n t (externalKnowledge n t) (.g1 (shareExp i)) := by
  simpa only [dropLastTerm, dropLastExp_shareExp_castSucc] using
    derivable_dropLastTerm_external ht hderiv

/-! ### General symbolic secrecy and Lemmas 6.1, 6.2, and 6.3 -/

/-- General coalition secrecy theorem: any coalition `C` with `C.card < t` cannot derive the
symmetric key `k`, nor any honest holder `h ∉ C`'s secret share `s_h` (in either `G₁` or payload
form). -/
theorem coalition_cannot_derive_secret_or_honest_share {n t : ℕ} {C : Finset (Fin n)}
    (hC : C.card < t) :
    ¬ Derivable n t (coalitionKnowledge n t C) (.payload secretKeyTerm) ∧
      ∀ h : Fin n, h ∉ C →
        ¬ Derivable n t (coalitionKnowledge n t C) (.g1 (shareExp h)) ∧
          ¬ Derivable n t (coalitionKnowledge n t C) (.payload (sharePayload h)) := by
  refine ⟨?_, fun h hh ↦ ⟨?_, ?_⟩⟩
  · intro hk
    have h0 := (derivable_coalitionKnowledge_imp_allowed hC hk).1
    simp [secretKeyTerm] at h0
  · intro hs
    exact not_isSafeG1Exp_shareExp hh (derivable_coalitionKnowledge_imp_allowed hC hs)
  · intro hs
    exact not_isSafeG1Exp_shareExp hh
      (derivable_coalitionKnowledge_imp_allowed hC (.payload_to_g1 hs))

/-- **Lemma 6.1 (`\label{lemma: tamarin}`, `main.tex:348-355`)**:
For `n = 3` secret holders (and any valid threshold `1 ≤ t`, in particular `t = 3` matching the
exact public broadcast `(g₁, g₂, pk₁, pk₂, pk₃, g₁^r, g₂^r, α₃)` in `main.tex:349`), an external
adversary cannot derive any holder's secret share `s_i` (`i : Fin 3`) before the corresponding
holder submits it, nor the symmetric key `k`. -/
theorem lemma_6_1_tamarin_three_holders {t : ℕ} (ht : 1 ≤ t) :
    (∀ i : Fin 3,
      ¬ Derivable 3 t (externalKnowledge 3 t) (.g1 (shareExp i)) ∧
        ¬ Derivable 3 t (externalKnowledge 3 t) (.payload (sharePayload i))) ∧
      ¬ Derivable 3 t (externalKnowledge 3 t) (.payload secretKeyTerm) := by
  have hC : (∅ : Finset (Fin 3)).card < t := by simpa using Nat.pos_of_ne_zero (by omega)
  have h := coalition_cannot_derive_secret_or_honest_share (n := 3) hC
  rw [coalitionKnowledge_empty] at h
  exact ⟨fun i ↦ h.2 i (Finset.notMem_empty i), h.1⟩

/-- Specialization of Lemma 6.1 to the exact 3-holder, threshold-3 public knowledge
`(g₁, g₂, pk₁, pk₂, pk₃, g₁^r, g₂^r, α₃)` (`main.tex:349`). -/
theorem lemma_6_1_tamarin_three_holders_exact :
    (∀ i : Fin 3,
      ¬ Derivable 3 3 (externalKnowledge 3 3) (.g1 (shareExp i)) ∧
        ¬ Derivable 3 3 (externalKnowledge 3 3) (.payload (sharePayload i))) ∧
      ¬ Derivable 3 3 (externalKnowledge 3 3) (.payload secretKeyTerm) :=
  lemma_6_1_tamarin_three_holders (t := 3) (by decide)

/-- **Lemma 6.2 (`\label{lemma: any_external}`, `main.tex:359-367`)**:
Irrespective of the total number of secret holders `n` (with any threshold `1 ≤ t`), an external
adversary cannot obtain any holder's secret share `s_i` (`i : Fin n`) before its respective holder
submits it, nor the symmetric key `k`. -/
theorem lemma_6_2_any_external_adversary {n t : ℕ} (ht : 1 ≤ t) :
    (∀ i : Fin n,
      ¬ Derivable n t (externalKnowledge n t) (.g1 (shareExp i)) ∧
        ¬ Derivable n t (externalKnowledge n t) (.payload (sharePayload i))) ∧
      ¬ Derivable n t (externalKnowledge n t) (.payload secretKeyTerm) := by
  have hC : (∅ : Finset (Fin n)).card < t := by simpa using Nat.pos_of_ne_zero (by omega)
  have h := coalition_cannot_derive_secret_or_honest_share (n := n) hC
  rw [coalitionKnowledge_empty] at h
  exact ⟨fun i ↦ h.2 i (Finset.notMem_empty i), h.1⟩

/-- **Lemma 6.3 (`\label{lemma: adversarial_secret_holders}`, `main.tex:371-378`)**:
For any system with `n ≥ 3` secret holders and threshold `t > n / 2` (`n < 2 * t`, `t ≤ n`),
any coalition `C` of at most `t - 1` malicious secret holders (`C.card ≤ t - 1`):
1. cannot derive the symmetric key `k` before an honest holder submits its share;
2. cannot derive any honest holder `h ∉ C`'s secret share `s_h` (in `G₁` or payload form); and
3. leaves at least one honest holder `h ∉ C` (and satisfies `2 ≤ t`). -/
theorem lemma_6_3_adversarial_secret_holders {n t : ℕ} (hn : 3 ≤ n) (ht_maj : n < 2 * t)
    (ht_le : t ≤ n) (C : Finset (Fin n)) (hC : C.card ≤ t - 1) :
    ¬ Derivable n t (coalitionKnowledge n t C) (.payload secretKeyTerm) ∧
      (∀ h : Fin n, h ∉ C →
        ¬ Derivable n t (coalitionKnowledge n t C) (.g1 (shareExp h)) ∧
          ¬ Derivable n t (coalitionKnowledge n t C) (.payload (sharePayload h))) ∧
      (2 ≤ t ∧ ∃ h : Fin n, h ∉ C) := by
  have ht2 : 2 ≤ t := by omega
  have hCt : C.card < t := by omega
  have hsec := coalition_cannot_derive_secret_or_honest_share (n := n) hCt
  have hhon : ∃ h : Fin n, h ∉ C := by
    have hlt : C.card < (Finset.univ : Finset (Fin n)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨h, _, hh⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    exact ⟨h, hh⟩
  exact ⟨hsec.1, hsec.2, ht2, hhon⟩

end Papers.arxiv_2401_05947
