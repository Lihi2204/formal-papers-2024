module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Hamid R. Sadjadpour,
   Zouheir Rezki, "On the Semantic Security in the General Bounded Storage Model: A New Proof",
   arXiv:2403.18935, https://arxiv.org/abs/2403.18935. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Defs
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.UniformSampling

import Mathlib.Data.ZMod.Basic
import TauCeti.Probability.Independence.Basic

/-!
# Maurer's Bounded-Storage Encryption Protocol and Key-Independence Lemmas

Formalization of Section II.A (Maurer's bounded-storage encryption and decryption protocol,
Algorithm 1) and Section III Lemmas 4 and 5 of Mohammad Moltafet, Hamid R. Sadjadpour, and
Zouheir Rezki, *"On the Semantic Security in the General Bounded Storage Model: A New Proof"*
(`arXiv:2403.18935v1`, `Main.tex`).

## Main declarations

- **Protocol spaces and operations** (`Section II.A`):
  - `Papers.«arxiv-2403.18935».AlphaSpace`, `Papers.«arxiv-2403.18935».KeySpace`,
    `Papers.«arxiv-2403.18935».Message`: public random string $\{0,1\}^{kn}$, secret key
    $\mathbb{Z}_n^k$, and plaintext/ciphertext space $\{0,1\}^m$.
  - `Papers.«arxiv-2403.18935».subKey`, `Papers.«arxiv-2403.18935».finalKeyBit`,
    `Papers.«arxiv-2403.18935».finalKey`, `Papers.«arxiv-2403.18935».puncturedKey`:
    sub-keys $\mathbf{S}^{(i)} = \mathbf{Z} + i \cdot \bm{1}$, final key bits
    $X_i = \mathbf{Z}(i, \boldsymbol{\alpha}) =
    \bigoplus_{j=1}^k \boldsymbol{\alpha}^{(j)}[S_j^{(i)}]$, and punctured key $\mathbf{X}^{-i}$.
  - `Papers.«arxiv-2403.18935».encrypt`, `Papers.«arxiv-2403.18935».decrypt`,
    `Papers.«arxiv-2403.18935».decrypt_encrypt`: one-time-pad XOR encryption and exact
    decryption correctness.
- **Uniform probability space and independence** (`Section III`):
  - `Papers.«arxiv-2403.18935».uniformProb`,
    `Papers.«arxiv-2403.18935».uniformProb_real_setOf`: canonical uniform probability
    measure on finite spaces via `ProbabilityTheory.uniformOn Set.univ`.
  - `Papers.«arxiv-2403.18935».finalKeyBit_iIndepFun`,
    `Papers.«arxiv-2403.18935».finalKey_prob_eq`: mutual statistical independence (and
    uniform distribution for $k \ge 1$) of $X_1, \dots, X_m$ given any fixed secret key
    $\underline{Z}$ when $m \le n$.
  - `Papers.«arxiv-2403.18935».puncturedKey_cond_prob_eq`,
    `Papers.«arxiv-2403.18935».indepFun_key_puncturedKey`: statistical independence of
    $\mathbf{Z}$ and $\mathbf{X}^{-i}$ when $m \le n$.

## Source correspondence

- Equations `\eqref{eq1}`, `\eqref{eq2ql}`, and Algorithm `\ref{Alg_Prot}` (lines 130–188):
  `subKey`, `finalKeyBit`, `finalKey`, `encrypt`, `decrypt`, `decrypt_encrypt`.
- Lemma `\label{comp-ind-final}` (lines 322–328; proof lines 541–547):
  `finalKeyBit_iIndepFun`, `finalKey_prob_eq`.
- Lemma `\label{xizin}` (lines 333–339; proof lines 548–567):
  `puncturedKey_prob_given_key_eq`, `puncturedKey_cond_prob_eq`, `indepFun_key_puncturedKey`.

## Formalization notes

None in Section II.A protocol definitions or Lemmas `\label{comp-ind-final}` and `\label{xizin}`.
The standing size condition $m \le n$ (Section II.A, line 134, $m < n$) and positivity $n \ge 1$
(`[NeZero n]`) are stated explicitly in theorem signatures.
-/

@[expose] public section

namespace Papers.arxiv_2403_18935

open MeasureTheory ProbabilityTheory

/-- Public random string space $\{0,1\}^{kn}$ organized as $k$ blocks of $n$ bits. -/
abbrev AlphaSpace (k n : ℕ) : Type := Fin k → Fin n → Bool

/-- Secret key space $\mathbb{Z}_n^k$. -/
abbrev KeySpace (k n : ℕ) : Type := Fin k → ZMod n

/-- Binary message and ciphertext space $\{0,1\}^m$. -/
abbrev Message (m : ℕ) : Type := Fin m → Bool

/-- Recursive XOR fold of a finite Boolean family `Fin k → Bool`. -/
def xorSum : {k : ℕ} → (Fin k → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => xor (f 0) (xorSum (fun j ↦ f j.succ))

@[simp]
theorem xorSum_zero (f : Fin 0 → Bool) : xorSum f = false := rfl

@[simp]
theorem xorSum_succ {k : ℕ} (f : Fin (k + 1) → Bool) :
    xorSum f = xor (f 0) (xorSum (fun j ↦ f j.succ)) := rfl

@[simp]
theorem xorSum_xor {k : ℕ} (f g : Fin k → Bool) :
    xorSum (fun j ↦ xor (f j) (g j)) = xor (xorSum f) (xorSum g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [xorSum_succ, ih]
    cases f 0 <;> cases g 0 <;> cases xorSum (fun j : Fin k ↦ f j.succ) <;>
      cases xorSum (fun j : Fin k ↦ g j.succ) <;> rfl

/-- Bitwise XOR on public random strings `AlphaSpace k n`. -/
def alphaXor {k n : ℕ} (α α' : AlphaSpace k n) : AlphaSpace k n :=
  fun j t ↦ xor (α j t) (α' j t)

@[simp]
theorem alphaXor_apply {k n : ℕ} (α α' : AlphaSpace k n) (j : Fin k) (t : Fin n) :
    alphaXor α α' j t = xor (α j t) (α' j t) := rfl

@[simp]
theorem alphaXor_self {k n : ℕ} (α : AlphaSpace k n) :
    alphaXor α α = fun _ _ ↦ false := by
  ext j t
  simp

theorem alphaXor_comm {k n : ℕ} (α α' : AlphaSpace k n) :
    alphaXor α α' = alphaXor α' α := by
  ext j t
  exact Bool.xor_comm _ _

theorem alphaXor_assoc {k n : ℕ} (α₁ α₂ α₃ : AlphaSpace k n) :
    alphaXor (alphaXor α₁ α₂) α₃ = alphaXor α₁ (alphaXor α₂ α₃) := by
  ext j t
  exact Bool.xor_assoc _ _ _

/-- The $i$-th sub-key $\mathbf{S}^{(i)} = \mathbf{Z} + i \cdot \bm{1} \in \mathbb{Z}_n^k$
(0-indexed `i : Fin m`). -/
def subKey {k n m : ℕ} (Z : KeySpace k n) (i : Fin m) : KeySpace k n :=
  fun j ↦ Z j + (i : ZMod n)

@[simp]
theorem subKey_apply {k n m : ℕ} (Z : KeySpace k n) (i : Fin m) (j : Fin k) :
    subKey Z i j = Z j + (i : ZMod n) := rfl

/-- The $i$-th bit of the final key $X_i = \mathbf{Z}(i, \boldsymbol{\alpha}) =
\bigoplus_{j=1}^k \boldsymbol{\alpha}^{(j)}[S_j^{(i)}]$. -/
def finalKeyBit {k n m : ℕ} [NeZero n]
    (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) : Bool :=
  xorSum (fun j : Fin k ↦ α j ⟨(subKey Z i j).val, ZMod.val_lt _⟩)

theorem finalKeyBit_def {k n m : ℕ} [NeZero n]
    (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) :
    finalKeyBit α Z i =
      xorSum (fun j : Fin k ↦ α j ⟨(subKey Z i j).val, ZMod.val_lt _⟩) := rfl

@[simp]
theorem finalKeyBit_zero {n m : ℕ} [NeZero n]
    (α : AlphaSpace 0 n) (Z : KeySpace 0 n) (i : Fin m) :
    finalKeyBit α Z i = false := rfl

theorem finalKeyBit_succ {k n m : ℕ} [NeZero n]
    (α : AlphaSpace (k + 1) n) (Z : KeySpace (k + 1) n) (i : Fin m) :
    finalKeyBit α Z i =
      xor (α 0 ⟨(subKey Z i 0).val, ZMod.val_lt _⟩)
        (finalKeyBit (fun j ↦ α j.succ) (fun j ↦ Z j.succ) i) := rfl

@[simp]
theorem finalKeyBit_alphaXor {k n m : ℕ} [NeZero n]
    (α α' : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) :
    finalKeyBit (alphaXor α α') Z i =
      xor (finalKeyBit α Z i) (finalKeyBit α' Z i) :=
  xorSum_xor _ _

/-- The $m$-bit final key $\mathbf{X} = (X_1, \dots, X_m) \in \{0,1\}^m$. -/
def finalKey {k n m : ℕ} [NeZero n]
    (α : AlphaSpace k n) (Z : KeySpace k n) : Message m :=
  fun i ↦ finalKeyBit α Z i

@[simp]
theorem finalKey_apply {k n m : ℕ} [NeZero n]
    (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) :
    finalKey α Z i = finalKeyBit α Z i := rfl

/-- The punctured final key $\mathbf{X}^{-i}$ omitting coordinate $i \in \mathrm{Fin}\, m$. -/
def puncturedKey {k n m : ℕ} [NeZero n]
    (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) : {l : Fin m // l ≠ i} → Bool :=
  fun l ↦ finalKeyBit α Z l.1

@[simp]
theorem puncturedKey_apply {k n m : ℕ} [NeZero n]
    (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) (l : {l : Fin m // l ≠ i}) :
    puncturedKey α Z i l = finalKeyBit α Z l.1 := rfl

/-- One-time-pad encryption $\mathbf{C} = \mathbf{M} \oplus \mathbf{X}$ of the bounded-storage
protocol. -/
def encrypt {k n m : ℕ} [NeZero n]
    (M : Message m) (α : AlphaSpace k n) (Z : KeySpace k n) : Message m :=
  fun i ↦ xor (M i) (finalKeyBit α Z i)

@[simp]
theorem encrypt_apply {k n m : ℕ} [NeZero n]
    (M : Message m) (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) :
    encrypt M α Z i = xor (M i) (finalKeyBit α Z i) := rfl

/-- One-time-pad decryption $\mathbf{M} = \mathbf{C} \oplus \mathbf{X}$ of the bounded-storage
protocol. -/
def decrypt {k n m : ℕ} [NeZero n]
    (C : Message m) (α : AlphaSpace k n) (Z : KeySpace k n) : Message m :=
  fun i ↦ xor (C i) (finalKeyBit α Z i)

@[simp]
theorem decrypt_apply {k n m : ℕ} [NeZero n]
    (C : Message m) (α : AlphaSpace k n) (Z : KeySpace k n) (i : Fin m) :
    decrypt C α Z i = xor (C i) (finalKeyBit α Z i) := rfl

/-- Exact decryption correctness $\mathbf{C} \oplus \mathbf{X} = \mathbf{M}$. -/
@[simp]
theorem decrypt_encrypt {k n m : ℕ} [NeZero n]
    (M : Message m) (α : AlphaSpace k n) (Z : KeySpace k n) :
    decrypt (encrypt M α Z) α Z = M := by
  ext i
  simp

/-- Exact encryption-after-decryption identity $\mathbf{M} \oplus \mathbf{X} = \mathbf{C}$. -/
@[simp]
theorem encrypt_decrypt {k n m : ℕ} [NeZero n]
    (C : Message m) (α : AlphaSpace k n) (Z : KeySpace k n) :
    encrypt (decrypt C α Z) α Z = C := by
  ext i
  simp

/-- Canonical uniform probability measure on a finite nonempty measurable space `Ω`. -/
noncomputable def uniformProb (Ω : Type*) [MeasurableSpace Ω] : Measure Ω :=
  ProbabilityTheory.uniformOn (Set.univ : Set Ω)

instance instIsProbabilityMeasureUniformProb
    (Ω : Type*) [Finite Ω] [Nonempty Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω] :
    IsProbabilityMeasure (uniformProb Ω) :=
  ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Real probability of a decidable predicate under `uniformProb Ω` equals the counting ratio. -/
theorem uniformProb_real_setOf {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (P : Ω → Prop) [DecidablePred P] :
    (uniformProb Ω).real {ω | P ω} =
      ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  have hset : {ω : Ω | P ω} = (Finset.univ.filter P : Set Ω) := by
    ext ω
    simp
  have huniv : (Set.univ : Set Ω) = ((Finset.univ : Finset Ω) : Set Ω) := by
    simp
  rw [uniformProb, Measure.real, ProbabilityTheory.uniformOn, ProbabilityTheory.cond,
    Measure.restrict_univ, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_inv, hset, huniv,
    Measure.count_apply_finset, Measure.count_apply_finset,
    Finset.card_univ]
  simp [div_eq_inv_mul]

/-- Real probability of a decidable predicate on a product space under `uniformProb`. -/
theorem uniformProb_real_prod_setOf {Ω₁ Ω₂ : Type*}
    [Fintype Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Fintype Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P : Ω₁ × Ω₂ → Prop) [DecidablePred P] :
    (uniformProb (Ω₁ × Ω₂)).real {p | P p} =
      ((Finset.univ.filter P).card : ℝ) / ((Fintype.card Ω₁ : ℝ) * (Fintype.card Ω₂ : ℝ)) := by
  rw [uniformProb_real_setOf, Fintype.card_prod, Nat.cast_mul]

private theorem subKey_coord_injective {n m : ℕ} [NeZero n] (hm : m ≤ n) (z : ZMod n) :
    Function.Injective (fun i : Fin m ↦ (⟨(z + (i : ZMod n)).val, ZMod.val_lt _⟩ : Fin n)) := by
  intro i i' h
  have hval : (z + (i : ZMod n)).val = (z + (i' : ZMod n)).val := congrArg Fin.val h
  have hz : z + (i : ZMod n) = z + (i' : ZMod n) := ZMod.val_injective n hval
  have hi : (i : ZMod n) = (i' : ZMod n) := add_left_cancel hz
  have hival : ((i : ZMod n)).val = ((i' : ZMod n)).val := congrArg ZMod.val hi
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hm),
    Nat.mod_eq_of_lt (lt_of_lt_of_le i'.isLt hm)] at hival
  exact Fin.ext hival

private noncomputable def usedCoordEquiv {n m : ℕ} [NeZero n]
    (hm : m ≤ n) (z : ZMod n) (S : Finset (Fin m)) :
    S ≃ {t : Fin n // t ∈ S.image (fun i : Fin m ↦ ⟨(z + (i : ZMod n)).val, ZMod.val_lt _⟩)} where
  toFun i := ⟨⟨(z + (i.1 : ZMod n)).val, ZMod.val_lt _⟩, Finset.mem_image_of_mem _ i.2⟩
  invFun t := ⟨(Finset.mem_image.mp t.2).choose, (Finset.mem_image.mp t.2).choose_spec.1⟩
  left_inv i := Subtype.ext (subKey_coord_injective hm z
    (Finset.mem_image.mp (Finset.mem_image_of_mem
      (fun i : Fin m ↦ (⟨(z + (i : ZMod n)).val, ZMod.val_lt _⟩ : Fin n)) i.2)).choose_spec.2)
  right_inv t := Subtype.ext (Finset.mem_image.mp t.2).choose_spec.2

/-- Exact cardinality of the set of random strings $\boldsymbol{\alpha}$ matching prescribed values
`y` on any subset `S : Finset (Fin m)` of final key coordinates when $1 \le k$ and $m \le n$. -/
theorem card_alphaSpace_filter_subset {k n m : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hm : m ≤ n) (Z : KeySpace k n) (S : Finset (Fin m)) (y : S → Bool) :
    (Finset.univ.filter (fun α : AlphaSpace k n ↦ ∀ i : S, finalKeyBit α Z i.1 = y i)).card =
      2 ^ (k * n - S.card) := by
  classical
  cases k with
  | zero => omega
  | succ k' =>
    let coord0 : Fin m → Fin n := fun i ↦ ⟨(Z 0 + (i : ZMod n)).val, ZMod.val_lt _⟩
    let used : Finset (Fin n) := S.image coord0
    let eUsed := usedCoordEquiv hm (Z 0) S
    let ZRest : KeySpace k' n := fun j ↦ Z j.succ
    let e : {α : AlphaSpace (k' + 1) n // ∀ i : S, finalKeyBit α Z i.1 = y i} ≃
        AlphaSpace k' n × ({t : Fin n // t ∉ used} → Bool) :=
      { toFun := fun ⟨α, _⟩ ↦ (fun j ↦ α j.succ, fun t ↦ α 0 t.1)
        invFun := fun ⟨αRest, βFree⟩ ↦
          ⟨Fin.cons (fun t : Fin n ↦
            if ht : t ∈ used then
              let i := eUsed.symm ⟨t, ht⟩
              xor (y i) (finalKeyBit αRest ZRest i.1)
            else βFree ⟨t, ht⟩) αRest, fun i ↦ by
            have hmem : coord0 i.1 ∈ used := Finset.mem_image_of_mem coord0 i.2
            have heq : eUsed.symm ⟨coord0 i.1, hmem⟩ = i := eUsed.symm_apply_apply i
            rw [finalKeyBit_succ]
            change xor (if ht : coord0 i.1 ∈ used then
              let i' := eUsed.symm ⟨coord0 i.1, ht⟩
              xor (y i') (finalKeyBit αRest ZRest i'.1)
              else βFree ⟨coord0 i.1, ht⟩) (finalKeyBit αRest ZRest i.1) = y i
            split_ifs
            rw [heq, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]⟩
        left_inv := fun ⟨α, hα⟩ ↦ by
          ext j t
          cases j using Fin.cases with
          | zero =>
            simp only [Fin.cons_zero]
            split_ifs with ht
            · obtain ⟨i, hi, hit⟩ := Finset.mem_image.mp ht
              have heq : eUsed.symm ⟨t, ht⟩ = ⟨i, hi⟩ :=
                eUsed.injective ((eUsed.apply_symm_apply ⟨t, ht⟩).trans (Subtype.ext hit.symm))
              rw [heq]
              have hbit := hα ⟨i, hi⟩
              rw [finalKeyBit_succ] at hbit
              have hcoord : (⟨(subKey Z i 0).val, ZMod.val_lt _⟩ : Fin n) = t := hit
              change xor (y ⟨i, hi⟩) (finalKeyBit (fun j ↦ α j.succ) ZRest i) = α 0 t
              rw [← hbit, ← hcoord, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
            · rfl
          | succ j' => rfl
        right_inv := fun ⟨αRest, βFree⟩ ↦ by
          ext j t
          · rfl
          · simp only [Fin.cons_zero]
            split_ifs with ht
            · exact absurd ht j.2
            · rfl }
    rw [← Fintype.card_coe]
    have hcard_e := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin] at hcard_e
    have hused : used.card = S.card :=
      Finset.card_image_of_injective S (subKey_coord_injective hm (Z 0))
    have hcomp : Fintype.card {t : Fin n // t ∉ used} = n - S.card := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hused]
    have hle : S.card ≤ n := by
      rw [← hused]
      simpa using Finset.card_le_univ used
    have hexp : k' * n + (n - S.card) = (k' + 1) * n - S.card := by
      rw [Nat.succ_mul, Nat.add_sub_assoc hle]
    rw [hcomp, ← pow_mul, mul_comm n k', ← pow_add, hexp] at hcard_e
    simpa using hcard_e

private theorem card_filter_exists_eq {Ω ι : Type*} [Fintype Ω] [DecidableEq ι]
    (S : Finset ι) (f : Ω → ι) [DecidablePred (fun p : Ω ↦ ∃ x ∈ S, f p = x)] :
    (Finset.univ.filter (fun p : Ω ↦ ∃ x ∈ S, f p = x)).card =
      ∑ x ∈ S, (Finset.univ.filter (fun p : Ω ↦ f p = x)).card := by
  classical
  have hpart : Finset.univ.filter (fun p : Ω ↦ ∃ x ∈ S, f p = x) =
      S.biUnion (fun x ↦ Finset.univ.filter (fun p : Ω ↦ f p = x)) := by
    ext p
    simp
  have hdisj : Set.PairwiseDisjoint (S : Set ι)
      (fun x ↦ Finset.univ.filter (fun p : Ω ↦ f p = x)) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [Finset.filter_congr_decidable, hpart, Finset.card_biUnion hdisj]

/-- For any fixed secret key $\underline{Z} \in \mathbb{Z}_n^k$ and uniformly random
$\boldsymbol{\alpha} \stackrel{R}{\leftarrow} \{0,1\}^{kn}$,
the final key bits $X_1, \dots, X_m$ are mutually statistically independent when $m \le n$. -/
theorem finalKeyBit_iIndepFun {k n m : ℕ} [NeZero n] (hm : m ≤ n) (Z : KeySpace k n) :
    iIndepFun (fun (i : Fin m) (α : AlphaSpace k n) ↦ finalKeyBit α Z i)
      (uniformProb (AlphaSpace k n)) := by
  classical
  cases k with
  | zero =>
    refine TauCeti.Probability.iIndepFun_of_ae_eq_const_outside_subsingleton
      Set.subsingleton_empty fun i _ ↦ ⟨false, Filter.Eventually.of_forall fun α ↦ rfl⟩
  | succ k' =>
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    let T : Fin m → Finset Bool := fun i ↦ Finset.univ.filter (fun b : Bool ↦ b ∈ sets i)
    have hinter : (⋂ i ∈ S, (fun α : AlphaSpace (k' + 1) n ↦ finalKeyBit α Z i) ⁻¹' sets i) =
        {α : AlphaSpace (k' + 1) n | ∀ i ∈ S, finalKeyBit α Z i ∈ T i} := by
      ext α
      simp [T]
    have hcard_inter :
        (Finset.univ.filter (fun α : AlphaSpace (k' + 1) n ↦
          ∀ i ∈ S, finalKeyBit α Z i ∈ T i)).card =
        (∏ i ∈ S, (T i).card) * 2 ^ ((k' + 1) * n - S.card) := by
      let Y := (i : S) → T i
      let fiber : Y → Finset (AlphaSpace (k' + 1) n) := fun y ↦
        Finset.univ.filter (fun α ↦ ∀ i : S, finalKeyBit α Z i.1 = (y i).1)
      have hpart : Finset.univ.filter (fun α : AlphaSpace (k' + 1) n ↦
          ∀ i ∈ S, finalKeyBit α Z i ∈ T i) = Finset.univ.biUnion fiber := by
        ext α
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, fiber]
        constructor
        · intro hα
          exact ⟨fun i ↦ ⟨finalKeyBit α Z i.1, hα i.1 i.2⟩, fun i ↦ rfl⟩
        · rintro ⟨y, hy⟩ i hi
          have := hy ⟨i, hi⟩
          rw [this]
          exact (y ⟨i, hi⟩).2
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Y) fiber := by
        intro y₁ _ y₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro α h1 h2
        apply hne
        ext i
        have e1 := (Finset.mem_filter.mp h1).2 i
        have e2 := (Finset.mem_filter.mp h2).2 i
        exact e1.symm.trans e2
      rw [hpart, Finset.card_biUnion hdisj]
      have hfib : ∀ y : Y, (fiber y).card = 2 ^ ((k' + 1) * n - S.card) := fun y ↦
        card_alphaSpace_filter_subset (Nat.succ_pos k') hm Z S (fun i ↦ (y i).1)
      simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
      dsimp only [Y]
      rw [Fintype.card_pi]
      simp only [Fintype.card_coe]
      rw [Finset.prod_coe_sort S (fun i ↦ (T i).card)]
    have hsingle : ∀ i : Fin m,
        (uniformProb (AlphaSpace (k' + 1) n)).real
          ((fun α ↦ finalKeyBit α Z i) ⁻¹' sets i) = ((T i).card : ℝ) / 2 := by
      intro i
      have hpre : (fun α : AlphaSpace (k' + 1) n ↦ finalKeyBit α Z i) ⁻¹' sets i =
          {α | finalKeyBit α Z i ∈ T i} := by
        ext α
        simp [T]
      rw [hpre, uniformProb_real_setOf]
      have hc : (Finset.univ.filter (fun α : AlphaSpace (k' + 1) n ↦
          finalKeyBit α Z i ∈ T i)).card = (T i).card * 2 ^ ((k' + 1) * n - 1) := by
        have hex : Finset.univ.filter (fun α : AlphaSpace (k' + 1) n ↦
            finalKeyBit α Z i ∈ T i) =
            Finset.univ.filter (fun α : AlphaSpace (k' + 1) n ↦
              ∃ b ∈ T i, finalKeyBit α Z i = b) := by
          ext α
          simp
        rw [hex, card_filter_exists_eq]
        have hfib : ∀ b : Bool, (Finset.univ.filter (fun α : AlphaSpace (k' + 1) n ↦
            finalKeyBit α Z i = b)).card = 2 ^ ((k' + 1) * n - 1) := fun b ↦ by
          simpa using card_alphaSpace_filter_subset (Nat.succ_pos k') hm Z {i} (fun _ ↦ b)
        simp_rw [hfib, Finset.sum_const, smul_eq_mul]
      rw [hc, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_fin]
      have hpos : 1 ≤ (k' + 1) * n := by
        have hn : 1 ≤ n := NeZero.one_le
        nlinarith
      push_cast
      rw [← pow_mul, mul_comm n (k' + 1)]
      have hpow : (2 : ℝ) ^ ((k' + 1) * n) = (2 : ℝ) * (2 : ℝ) ^ ((k' + 1) * n - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [hpow]
      field_simp
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top (fun _ _ ↦
      measure_ne_top _ _))]
    rw [ENNReal.toReal_prod]
    change (uniformProb (AlphaSpace (k' + 1) n)).real
        (⋂ i ∈ S, (fun α ↦ finalKeyBit α Z i) ⁻¹' sets i) =
      ∏ i ∈ S, (uniformProb (AlphaSpace (k' + 1) n)).real
        ((fun α ↦ finalKeyBit α Z i) ⁻¹' sets i)
    rw [hinter]
    simp_rw [hsingle]
    rw [uniformProb_real_setOf, hcard_inter, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Fintype.card_fin]
    have hSn : S.card ≤ (k' + 1) * n := by
      have h1 : S.card ≤ m := by simpa using S.card_le_univ
      nlinarith
    push_cast
    rw [← pow_mul, mul_comm n (k' + 1)]
    have hpowS : (2 : ℝ) ^ ((k' + 1) * n) =
        (2 : ℝ) ^ S.card * (2 : ℝ) ^ ((k' + 1) * n - S.card) := by
      rw [← pow_add, Nat.add_sub_of_le hSn]
    rw [hpowS, Finset.prod_div_distrib, Finset.prod_const]
    field_simp

/-- Under $1 \le k$ and $m \le n$, for any fixed secret key $\underline{Z}$, the final key
$\mathbf{X}$ is uniformly distributed on $\{0,1\}^m$. -/
theorem finalKey_prob_eq {k n m : ℕ} [NeZero n]
    (hk : 1 ≤ k) (hm : m ≤ n) (Z : KeySpace k n) (x : Message m) :
    (uniformProb (AlphaSpace k n)).real {α | finalKey α Z = x} = 1 / (2 : ℝ) ^ m := by
  have hset : {α : AlphaSpace k n | finalKey α Z = x} =
      {α : AlphaSpace k n | ∀ i : (Finset.univ : Finset (Fin m)), finalKeyBit α Z i.1 = x i.1} := by
    ext α
    simp [funext_iff]
  rw [hset, uniformProb_real_setOf,
    card_alphaSpace_filter_subset hk hm Z Finset.univ (fun i ↦ x i.1)]
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin]
  have hmn : m ≤ k * n := by nlinarith
  push_cast
  rw [← pow_mul, mul_comm n k]
  have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ m * (2 : ℝ) ^ (k * n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hpow]
  field_simp

/-- Conditional distribution of $\mathbf{X}^{-i}$ given $\mathbf{Z} = \underline{z}$: uniform
$2^{-(m-1)}$ when $k \ge 1$ and point mass at `0` when $k = 0$, independent of $\underline{z}$. -/
theorem puncturedKey_prob_given_key_eq {k n m : ℕ} [NeZero n]
    (hm : m ≤ n) (i : Fin m) (z : KeySpace k n) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    (uniformProb (AlphaSpace k n)).real {α | puncturedKey α z i = xMinus} =
      if 1 ≤ k then 1 / (2 : ℝ) ^ (m - 1) else if xMinus = (fun _ ↦ false) then 1 else 0 := by
  classical
  by_cases hk : 1 ≤ k
  · simp only [hk, ↓reduceIte]
    let S : Finset (Fin m) := Finset.univ.erase i
    let y : S → Bool := fun l ↦ xMinus ⟨l.1, (Finset.mem_erase.mp l.2).1⟩
    have hset : {α : AlphaSpace k n | puncturedKey α z i = xMinus} =
        {α : AlphaSpace k n | ∀ l : S, finalKeyBit α z l.1 = y l} := by
      ext α
      simp only [Set.mem_ofPred_eq, funext_iff, puncturedKey_apply, Subtype.forall, S, y]
      constructor
      · intro h l hl
        exact h l (Finset.mem_erase.mp hl).1
      · intro h l hl
        exact h l (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
    rw [hset, uniformProb_real_setOf, card_alphaSpace_filter_subset hk hm z S y]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    have hScard : S.card = m - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hScard]
    have hmn : m - 1 ≤ k * n := by
      have hm1 : m - 1 ≤ m := Nat.sub_le m 1
      nlinarith
    push_cast
    rw [← pow_mul, mul_comm n k]
    have hpow : (2 : ℝ) ^ (k * n) = (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ (k * n - (m - 1)) := by
      rw [← pow_add, Nat.add_sub_of_le hmn]
    rw [hpow]
    field_simp
  · obtain rfl : k = 0 := by omega
    split_ifs with hx
    · subst hx
      have huniv : {α : AlphaSpace 0 n | puncturedKey α z i = fun _ ↦ false} = Set.univ := by
        ext α
        simp [funext_iff]
      rw [huniv, uniformProb_real_setOf]
      simp
    · have hempty : {α : AlphaSpace 0 n | puncturedKey α z i = xMinus} = ∅ := by
        ext α
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hne
        apply hx
        ext l
        exact (hne ▸ rfl : xMinus l = false)
      rw [hempty, uniformProb_real_setOf]
      simp

private theorem joint_key_puncturedKey_prob_eq {k n m : ℕ} [NeZero n]
    (i : Fin m) (z : KeySpace k n) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | puncturedKey p.1 p.2 i = xMinus ∧ p.2 = z} =
      (uniformProb (AlphaSpace k n)).real {α | puncturedKey α z i = xMinus} *
        (1 / (Fintype.card (KeySpace k n) : ℝ)) := by
  classical
  rw [uniformProb_real_prod_setOf, uniformProb_real_setOf]
  have hcard :
      (Finset.univ.filter (fun p : AlphaSpace k n × KeySpace k n ↦
        puncturedKey p.1 p.2 i = xMinus ∧ p.2 = z)).card =
      (Finset.univ.filter (fun α : AlphaSpace k n ↦ puncturedKey α z i = xMinus)).card := by
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro p hp
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hp).2
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h2 ▸ h1⟩
    · intro p₁ hp₁ p₂ hp₂ hfst
      have h2₁ := (Finset.mem_filter.mp hp₁).2.2
      have h2₂ := (Finset.mem_filter.mp hp₂).2.2
      exact Prod.ext hfst (h2₁.trans h2₂.symm)
    · intro α hα
      exact ⟨(α, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hα).2, rfl⟩,
        rfl⟩
  rw [hcard]
  ring

private theorem key_marginal_prob_eq {k n : ℕ} [NeZero n] (z : KeySpace k n) :
    (uniformProb (AlphaSpace k n × KeySpace k n)).real {p | p.2 = z} =
      1 / (Fintype.card (KeySpace k n) : ℝ) := by
  classical
  rw [uniformProb_real_prod_setOf]
  have hcard :
      (Finset.univ.filter (fun p : AlphaSpace k n × KeySpace k n ↦ p.2 = z)).card =
      Fintype.card (AlphaSpace k n) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ hfst
      exact Prod.ext hfst ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm)
    · intro α _; exact ⟨(α, z), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  rw [hcard]
  have hpos : (Fintype.card (AlphaSpace k n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

private theorem puncturedKey_marginal_prob_eq {k n m : ℕ} [NeZero n]
    (hm : m ≤ n) (i : Fin m) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    (uniformProb (AlphaSpace k n × KeySpace k n)).real {p | puncturedKey p.1 p.2 i = xMinus} =
      if 1 ≤ k then 1 / (2 : ℝ) ^ (m - 1) else if xMinus = (fun _ ↦ false) then 1 else 0 := by
  classical
  rw [uniformProb_real_prod_setOf]
  have hpart : Finset.univ.filter (fun p : AlphaSpace k n × KeySpace k n ↦
      puncturedKey p.1 p.2 i = xMinus) =
      (Finset.univ : Finset (KeySpace k n)).biUnion (fun z ↦
        (Finset.univ.filter (fun α : AlphaSpace k n ↦ puncturedKey α z i = xMinus)).image
          (fun α ↦ (α, z))) := by
    ext ⟨α, z⟩
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (KeySpace k n)) (fun z ↦
      (Finset.univ.filter (fun α : AlphaSpace k n ↦ puncturedKey α z i = xMinus)).image
        (fun α ↦ (α, z))) := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨α, z⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, rfl⟩ := h1
    obtain ⟨_, _, _, hz⟩ := h2
    exact hne hz.symm
  rw [hpart, Finset.card_biUnion hdisj]
  have hfib : ∀ z : KeySpace k n,
      (((Finset.univ.filter (fun α : AlphaSpace k n ↦ puncturedKey α z i = xMinus)).image
        (fun α ↦ (α, z))).card : ℝ) =
      (Fintype.card (AlphaSpace k n) : ℝ) *
        (if 1 ≤ k then 1 / (2 : ℝ) ^ (m - 1) else if xMinus = (fun _ ↦ false) then 1 else 0) := by
    intro z
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).1)]
    have hprob := puncturedKey_prob_given_key_eq hm i z xMinus
    rw [uniformProb_real_setOf] at hprob
    have hApos : (Fintype.card (AlphaSpace k n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [← hprob]
    field_simp
  push_cast
  simp_rw [hfib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hKpos : (Fintype.card (KeySpace k n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hApos : (Fintype.card (AlphaSpace k n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

/-- Conditional independence of the punctured final key given the secret key:
$\mathrm{Pr}(\mathbf{X}^{-i} = \underline{x}^{-i} \mid \mathbf{Z} = \underline{z}) =
\mathrm{Pr}(\mathbf{X}^{-i} = \underline{x}^{-i})$ whenever $m \le n$. -/
theorem puncturedKey_cond_prob_eq {k n m : ℕ} [NeZero n]
    (hm : m ≤ n) (i : Fin m) (z : KeySpace k n) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | puncturedKey p.1 p.2 i = xMinus ∧ p.2 = z} /
      (uniformProb (AlphaSpace k n × KeySpace k n)).real {p | p.2 = z} =
      (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | puncturedKey p.1 p.2 i = xMinus} := by
  rw [joint_key_puncturedKey_prob_eq i z xMinus, key_marginal_prob_eq z,
    puncturedKey_prob_given_key_eq hm i z xMinus, puncturedKey_marginal_prob_eq hm i xMinus]
  have hKpos : (1 / (Fintype.card (KeySpace k n) : ℝ)) ≠ 0 := by
    have : (Fintype.card (KeySpace k n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    positivity
  exact mul_div_cancel_right₀ _ hKpos

/-- Measure-theoretic independence of the secret key and punctured final key: for uniformly
random $\boldsymbol{\alpha} \stackrel{R}{\leftarrow} \{0,1\}^{kn}$ and
$\mathbf{Z} \stackrel{R}{\leftarrow} \mathbb{Z}_n^k$, the secret key $\mathbf{Z}$ and the
punctured final key $\mathbf{X}^{-i}$ are statistically independent whenever $m \le n$. -/
theorem indepFun_key_puncturedKey {k n m : ℕ} [NeZero n] (hm : m ≤ n) (i : Fin m) :
    IndepFun
      (fun p : AlphaSpace k n × KeySpace k n ↦ p.2)
      (fun p : AlphaSpace k n × KeySpace k n ↦ puncturedKey p.1 p.2 i)
      (uniformProb (AlphaSpace k n × KeySpace k n)) := by
  classical
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B _ _
  let Ω := AlphaSpace k n × KeySpace k n
  let μ := uniformProb Ω
  let f : Ω → KeySpace k n := fun p ↦ p.2
  let g : Ω → ({l : Fin m // l ≠ i} → Bool) := fun p ↦ puncturedKey p.1 p.2 i
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)),
    ENNReal.toReal_mul]
  change μ.real (f ⁻¹' A ∩ g ⁻¹' B) = μ.real (f ⁻¹' A) * μ.real (g ⁻¹' B)
  let FA : Finset (KeySpace k n) := Finset.univ.filter (fun z ↦ z ∈ A)
  let FB : Finset ({l : Fin m // l ≠ i} → Bool) := Finset.univ.filter (fun x ↦ x ∈ B)
  have hpoint : ∀ z x, μ.real {p : Ω | g p = x ∧ f p = z} =
      μ.real {p : Ω | f p = z} * μ.real {p : Ω | g p = x} := by
    intro z x
    have hcond := puncturedKey_cond_prob_eq hm i z x
    have hzpos : μ.real {p : Ω | f p = z} ≠ 0 := by
      rw [key_marginal_prob_eq z]
      have : (Fintype.card (KeySpace k n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      positivity
    calc μ.real {p : Ω | g p = x ∧ f p = z}
        = (μ.real {p : Ω | g p = x ∧ f p = z} / μ.real {p : Ω | f p = z}) *
            μ.real {p : Ω | f p = z} := (div_mul_cancel₀ _ hzpos).symm
      _ = μ.real {p : Ω | f p = z} * μ.real {p : Ω | g p = x} := by
            rw [hcond, mul_comm]
  have hinter : f ⁻¹' A ∩ g ⁻¹' B =
      {p : Ω | ∃ zx ∈ FA ×ˢ FB, (f p, g p) = zx} := by
    ext p
    simp [FA, FB, and_comm]
  have hfset : f ⁻¹' A = {p : Ω | ∃ z ∈ FA, f p = z} := by
    ext p
    simp [FA]
  have hgset : g ⁻¹' B = {p : Ω | ∃ x ∈ FB, g p = x} := by
    ext p
    simp [FB]
  rw [hinter, hfset, hgset, uniformProb_real_setOf, uniformProb_real_setOf, uniformProb_real_setOf,
    card_filter_exists_eq, Finset.sum_product, card_filter_exists_eq, card_filter_exists_eq]
  push_cast
  simp_rw [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
  have hp := hpoint z x
  have hpair : {p : Ω | (f p, g p) = (z, x)} = {p : Ω | g p = x ∧ f p = z} := by
    ext p
    simp [Prod.ext_iff, and_comm]
  rw [← hpair, uniformProb_real_setOf, uniformProb_real_setOf, uniformProb_real_setOf] at hp
  simpa [div_eq_mul_inv] using hp

end Papers.arxiv_2403_18935
