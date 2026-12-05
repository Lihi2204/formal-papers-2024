module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Alex Rusnak, Anton
   Yezhov, Dzianis Kanonik, Kateryna Kuznetsova, Oleksandr Domin, "Efficient and Universal
   Merkle Tree Inclusion Proofs via OR Aggregation", arXiv:2405.07941,
   https://arxiv.org/abs/2405.07941, DOI: https://doi.org/10.3390/cryptography8030028. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07941.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Information-Theoretic Lower Bounds for Universal Single-Hash Merkle Proofs (`arXiv:2405.07941`)

This module formally refutes the central compactness-plus-universality claim in Sections 3.3,
3.4, and 4.1 (Table 1) of Kuznetsov et al., *"Efficient and Universal Merkle Tree Inclusion
Proofs via OR Aggregation"* (`arXiv:2405.07941`, `paper.md:10,183,189,217`): namely, that a
single universal proof `π_ORroot` can have **proof size independent of the number of leaves**
`n = 2 ^ d` while being verifiable from **only a single leaf hash** (and optionally the Merkle
root), without sending all leaf hashes or per-leaf Merkle authentication paths.

All theorems are proved unconditionally under standard Lean axioms by elementary double counting
and binomial lower bounds, and hold against arbitrary (even computationally unbounded) provers
and verifiers.

## Main results

* `pow_mul_choose_le_choose_mul`, `div_pow_le_choose`: elementary `ℕ` binomial lower bounds
  `c ^ n * m.choose n ≤ (c * m).choose n` and `(M / n) ^ n ≤ M.choose n`.
* `card_choose_le_card_proof_exact`, `card_choose_le_card_proof_mul_root_exact`: any exact
  universal single-hash verifier over `n`-element leaf-hash sets requires
  `(Fintype.card Digest).choose n ≤ Fintype.card Proof` (or
  `≤ Fintype.card Proof * Fintype.card Root` when also given an auxiliary Merkle root).
* `merkle_exact_universal_proof_lower_bound`: direct lower bound
  `M.choose (2 ^ d) ≤ Fintype.card Proof * 2 ^ w` stated on genuine `Cslib.Crypto.merkleLeafLevel`
  and `Cslib.Crypto.merkleRoot` trees of depth `d`.
* `card_choose_le_card_proof_mul_choose_approx`, `pow_le_card_proof_approx`,
  `pow_le_card_proof_mul_root_approx`: even under approximate/probabilistic soundness allowing up
  to `m - n` false positives per proof with `c * m ≤ Fintype.card Digest`, the proof space must
  satisfy `c ^ n ≤ Fintype.card Proof * Fintype.card Root`.
* `no_constant_size_exact_universal_merkle_proof`,
  `no_constant_size_approx_universal_merkle_proof`: formal refutations showing that no constant
  bit-length `L` independent of `n = 2 ^ d` can exist for exact or even 50%-false-positive
  universal single-hash verification.
* `exact_universal_proof_paper_scale_lower_bound`: at the paper's own Section 3.1 scale
  (`n = 2 ^ 30` leaves, `256`-bit digests), any exact universal proof space has size at least
  `2 ^ (226 * 2 ^ 30 - 256)`.
* `universal_lower_bound_nonvacuity`: unconditional non-degenerate intended-domain witness
  inhabiting all standing hypotheses on genuine `Cslib.Crypto.merkleLeafLevel` trees.
-/

public section

namespace Papers.arxiv_2405_07941

open Cslib.Crypto

/-! ### Elementary binomial lower bounds -/

/-- For all `c ≥ 1` and `m, n : ℕ`, `c ^ n * m.choose n ≤ (c * m).choose n`. -/
theorem pow_mul_choose_le_choose_mul (c m n : ℕ) (hc : 1 ≤ c) :
    c ^ n * m.choose n ≤ (c * m).choose n := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [Nat.choose_eq_zero_of_lt (Nat.lt_succ_of_le hmn), mul_zero]
      exact Nat.zero_le _
    · push Not at hmn
      have h1 : c ^ (n + 1) * m.choose (n + 1) * (n + 1) =
          c * (m - n) * (c ^ n * m.choose n) := by
        rw [mul_assoc, Nat.choose_succ_right_eq m n, pow_succ]
        ring
      have h2 : c * (m - n) ≤ c * m - n := by
        rw [Nat.mul_sub_left_distrib]
        exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left n (by omega)) (c * m)
      have hstep : c ^ (n + 1) * m.choose (n + 1) * (n + 1) ≤
          (c * m).choose (n + 1) * (n + 1) := by
        calc c ^ (n + 1) * m.choose (n + 1) * (n + 1)
            = c * (m - n) * (c ^ n * m.choose n) := h1
          _ ≤ c * (m - n) * (c * m).choose n := Nat.mul_le_mul_left _ ih
          _ ≤ (c * m - n) * (c * m).choose n := Nat.mul_le_mul_right _ h2
          _ = (c * m).choose n * (c * m - n) := mul_comm _ _
          _ = (c * m).choose (n + 1) * (n + 1) := (Nat.choose_succ_right_eq (c * m) n).symm
      exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos n)

/-- Elementary lower bound `(M / n) ^ n ≤ M.choose n` whenever `1 ≤ n ≤ M`. -/
theorem div_pow_le_choose {M n : ℕ} (hn : 1 ≤ n) (hle : n ≤ M) :
    (M / n) ^ n ≤ M.choose n := by
  have hc : 1 ≤ M / n := Nat.div_pos hle hn
  calc (M / n) ^ n
      = (M / n) ^ n * n.choose n := by rw [Nat.choose_self, mul_one]
    _ ≤ (M / n * n).choose n := pow_mul_choose_le_choose_mul (M / n) n n hc
    _ ≤ M.choose n := Nat.choose_le_choose n (Nat.div_mul_le_self M n)

/-! ### Exact universal single-hash inclusion lower bounds -/

/-- **Exact universal single-hash proof lower bound**: if a verifier `V : Proof → Digest → Bool`
admits, for every `n`-element subset `S` of `Digest`, a universal proof `π` accepting `h` iff
`h ∈ S`, then `Fintype.card Proof ≥ (Fintype.card Digest).choose n`. -/
theorem card_choose_le_card_proof_exact {Proof Digest : Type*} [Fintype Proof] [Fintype Digest]
    {n : ℕ} (V : Proof → Digest → Bool)
    (huniv : ∀ S : Finset Digest, S.card = n →
      ∃ π : Proof, ∀ h : Digest, V π h = true ↔ h ∈ S) :
    (Fintype.card Digest).choose n ≤ Fintype.card Proof := by
  classical
  let prove : {S : Finset Digest // S ∈ (Finset.univ : Finset Digest).powersetCard n} → Proof :=
    fun S => (huniv S.1 (Finset.mem_powersetCard.mp S.2).2).choose
  have hspec : ∀ S : {S : Finset Digest // S ∈ (Finset.univ : Finset Digest).powersetCard n},
      ∀ h : Digest, V (prove S) h = true ↔ h ∈ S.1 :=
    fun S => (huniv S.1 (Finset.mem_powersetCard.mp S.2).2).choose_spec
  have hinj : Function.Injective prove := by
    intro S₁ S₂ hEq
    apply Subtype.ext
    ext h
    rw [← hspec S₁ h, hEq, hspec S₂ h]
  calc (Fintype.card Digest).choose n
      = ((Finset.univ : Finset Digest).powersetCard n).card := by
        rw [Finset.card_powersetCard, Finset.card_univ]
    _ = Fintype.card {S : Finset Digest // S ∈ (Finset.univ : Finset Digest).powersetCard n} :=
        (Fintype.card_coe _).symm
    _ ≤ Fintype.card Proof := Fintype.card_le_of_injective prove hinj

/-- **Exact universal single-hash proof lower bound with auxiliary root**: even if the verifier
also receives an auxiliary Merkle root `r : Root`, exact universal verification over `n`-element
subsets requires `(Fintype.card Digest).choose n ≤ Fintype.card Proof * Fintype.card Root`. -/
theorem card_choose_le_card_proof_mul_root_exact {Proof Root Digest : Type*} [Fintype Proof]
    [Fintype Root] [Fintype Digest] {n : ℕ} (V : Proof → Root → Digest → Bool)
    (huniv : ∀ S : Finset Digest, S.card = n →
      ∃ (π : Proof) (r : Root), ∀ h : Digest, V π r h = true ↔ h ∈ S) :
    (Fintype.card Digest).choose n ≤ Fintype.card Proof * Fintype.card Root := by
  have h := card_choose_le_card_proof_exact (Proof := Proof × Root) (n := n)
    (fun pr h => V pr.1 pr.2 h) (by
      intro S hS
      obtain ⟨π, r, hπr⟩ := huniv S hS
      exact ⟨(π, r), hπr⟩)
  simpa only [Fintype.card_prod] using h

private theorem list_ofFn_get_eq {α : Type*} {w : ℕ} (l : List α) (hl : l.length = w) :
    List.ofFn (fun t : Fin w => l[t.1]'(hl.symm ▸ t.2)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h₁ h₂
    simp

/-- **Direct Merkle-tree lower bound on `Cslib.Crypto.merkleLeafLevel` and `merkleRoot`**:
given a fixed-length (`w`-bit) hash `H k` and `M` blocks `blocks : Fin M → List Bool` with
pairwise distinct leaf hashes, any universal verifier `V : Proof → List Bool → List Bool → Bool`
that for every `2 ^ d`-leaf Merkle tree formed from `blocks` admits a proof `π : Proof` accepting
`h` against `merkleRoot H k leaves` iff `h ∈ merkleLeafLevel H k leaves` must satisfy
`M.choose (2 ^ d) ≤ Fintype.card Proof * 2 ^ w`. -/
theorem merkle_exact_universal_proof_lower_bound {Proof : Type*} [Fintype Proof]
    {H : List Bool → List Bool → List Bool} {k : List Bool} {w M d : ℕ}
    (hlen : ∀ x, (H k x).length = w) (blocks : Fin M → List Bool)
    (hinj : Function.Injective (fun i => H k (blocks i)))
    (V : Proof → List Bool → List Bool → Bool)
    (huniv : ∀ leaves : List (List Bool), leaves.length = 2 ^ d →
      (∀ b ∈ leaves, ∃ i : Fin M, blocks i = b) →
      ∃ π : Proof, ∀ h : List Bool,
        V π (merkleRoot H k leaves) h = true ↔ h ∈ merkleLeafLevel H k leaves) :
    M.choose (2 ^ d) ≤ Fintype.card Proof * 2 ^ w := by
  classical
  have hcard : ∀ S : Finset (Fin M), S.card = 2 ^ d →
      ∃ (π : Proof) (r : Fin w → Bool),
        ∀ i : Fin M, V π (List.ofFn r) (H k (blocks i)) = true ↔ i ∈ S := by
    intro S hS
    let leaves : List (List Bool) := S.toList.map blocks
    have hleaves_len : leaves.length = 2 ^ d := by
      simp [leaves, hS]
    have hleaves_mem : ∀ b ∈ leaves, ∃ i : Fin M, blocks i = b := by
      intro b hb
      rcases List.mem_map.mp hb with ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    obtain ⟨π, hπ⟩ := huniv leaves hleaves_len hleaves_mem
    have hrootLen : (merkleRoot H k leaves).length = w := length_merkleRoot hlen leaves
    let r : Fin w → Bool := fun t => (merkleRoot H k leaves)[t.1]'(hrootLen.symm ▸ t.2)
    refine ⟨π, r, ?_⟩
    intro i
    rw [list_ofFn_get_eq _ hrootLen, hπ, mem_merkleLeafLevel_iff_of_pow hleaves_len]
    constructor
    · rintro ⟨j, hj⟩
      have hjlt : j.1 < leaves.length := by omega
      rw [List.getD_eq_getElem _ _ hjlt] at hj
      have hmem_leaves : leaves[j.1] ∈ leaves := List.getElem_mem hjlt
      rcases List.mem_map.mp hmem_leaves with ⟨i', hi', hbi'⟩
      rw [← hbi'] at hj
      have hiEq : i' = i := hinj hj
      exact hiEq ▸ Finset.mem_toList.mp hi'
    · intro hiS
      have hmem_leaves : blocks i ∈ leaves :=
        List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hiS, rfl⟩
      obtain ⟨j, hjlt, hbj⟩ := List.getElem_of_mem hmem_leaves
      refine ⟨⟨j, by omega⟩, ?_⟩
      rw [List.getD_eq_getElem _ _ hjlt, hbj]
  have hbound := card_choose_le_card_proof_mul_root_exact
    (Proof := Proof) (Root := Fin w → Bool) (Digest := Fin M) (n := 2 ^ d)
    (fun π r i => V π (List.ofFn r) (H k (blocks i))) hcard
  simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool] using hbound

/-! ### Approximate / false-positive universal proof lower bounds -/

/-- **Double-counting lower bound under false-positive tolerance**: if for every `n`-element
subset `S` of `Digest`, there exists `π : Proof` accepting every `h ∈ S` and accepting at most
`m` digests in total, then `(Fintype.card Digest).choose n ≤ Fintype.card Proof * m.choose n`. -/
theorem card_choose_le_card_proof_mul_choose_approx {Proof Digest : Type*} [Fintype Proof]
    [Fintype Digest] {n m : ℕ} (V : Proof → Digest → Bool)
    (huniv : ∀ S : Finset Digest, S.card = n →
      ∃ π : Proof, (∀ h ∈ S, V π h = true) ∧
        (Finset.univ.filter fun h : Digest => V π h = true).card ≤ m) :
    (Fintype.card Digest).choose n ≤ Fintype.card Proof * m.choose n := by
  classical
  let acceptSet : Proof → Finset Digest := fun π =>
    Finset.univ.filter fun h : Digest => V π h = true
  let goodProofs : Finset Proof :=
    Finset.univ.filter fun π : Proof => (acceptSet π).card ≤ m
  have hsub : (Finset.univ : Finset Digest).powersetCard n ⊆
      goodProofs.biUnion fun π => (acceptSet π).powersetCard n := by
    intro S hS
    have hcardS : S.card = n := (Finset.mem_powersetCard.mp hS).2
    obtain ⟨π, hcomp, hfp⟩ := huniv S hcardS
    refine Finset.mem_biUnion.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ π, hfp⟩, ?_⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, hcardS⟩
    intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ h, hcomp h hh⟩
  have hcard1 : ((Finset.univ : Finset Digest).powersetCard n).card ≤
      ∑ π ∈ goodProofs, ((acceptSet π).powersetCard n).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcard2 : ∑ π ∈ goodProofs, ((acceptSet π).powersetCard n).card ≤
      goodProofs.card * m.choose n := by
    calc ∑ π ∈ goodProofs, ((acceptSet π).powersetCard n).card
        ≤ ∑ _π ∈ goodProofs, m.choose n := by
          refine Finset.sum_le_sum fun π hπ => ?_
          rw [Finset.card_powersetCard]
          exact Nat.choose_le_choose n (Finset.mem_filter.mp hπ).2
      _ = goodProofs.card * m.choose n := by simp
  have hgood : goodProofs.card ≤ Fintype.card Proof := by
    simpa only [Finset.card_univ] using Finset.card_filter_le (Finset.univ : Finset Proof) _
  calc (Fintype.card Digest).choose n
      = ((Finset.univ : Finset Digest).powersetCard n).card := by
        rw [Finset.card_powersetCard, Finset.card_univ]
    _ ≤ goodProofs.card * m.choose n := hcard1.trans hcard2
    _ ≤ Fintype.card Proof * m.choose n := Nat.mul_le_mul_right _ hgood

/-- **Exponential-in-`n` lower bound under false-positive rate `≤ 1 / c`**: if every valid proof
for an `n`-element subset accepts at most `m` digests with `n ≤ m` and `c * m ≤ Fintype.card Digest`
(`1 ≤ c`), then `c ^ n ≤ Fintype.card Proof`. -/
theorem pow_le_card_proof_approx {Proof Digest : Type*} [Fintype Proof] [Fintype Digest]
    {n m c : ℕ} (hc : 1 ≤ c) (hnm : n ≤ m)
    (hcm : c * m ≤ Fintype.card Digest) (V : Proof → Digest → Bool)
    (huniv : ∀ S : Finset Digest, S.card = n →
      ∃ π : Proof, (∀ h ∈ S, V π h = true) ∧
        (Finset.univ.filter fun h : Digest => V π h = true).card ≤ m) :
    c ^ n ≤ Fintype.card Proof := by
  have hchoose : c ^ n * m.choose n ≤ Fintype.card Proof * m.choose n :=
    calc c ^ n * m.choose n
        ≤ (c * m).choose n := pow_mul_choose_le_choose_mul c m n hc
      _ ≤ (Fintype.card Digest).choose n := Nat.choose_le_choose n hcm
      _ ≤ Fintype.card Proof * m.choose n :=
        card_choose_le_card_proof_mul_choose_approx V huniv
  exact Nat.le_of_mul_le_mul_right hchoose (Nat.choose_pos hnm)

/-- **Exponential-in-`n` lower bound with auxiliary root under false-positive tolerance**: even
when the verifier also receives an auxiliary Merkle root `r : Root`, allowing false-positive
acceptance sets of size up to `m` (`n ≤ m`, `c * m ≤ Fintype.card Digest`, `1 ≤ c`) forces
`c ^ n ≤ Fintype.card Proof * Fintype.card Root`. -/
theorem pow_le_card_proof_mul_root_approx {Proof Root Digest : Type*} [Fintype Proof]
    [Fintype Root] [Fintype Digest] {n m c : ℕ} (hc : 1 ≤ c) (hnm : n ≤ m)
    (hcm : c * m ≤ Fintype.card Digest) (V : Proof → Root → Digest → Bool)
    (huniv : ∀ S : Finset Digest, S.card = n →
      ∃ (π : Proof) (r : Root), (∀ h ∈ S, V π r h = true) ∧
        (Finset.univ.filter fun h : Digest => V π r h = true).card ≤ m) :
    c ^ n ≤ Fintype.card Proof * Fintype.card Root := by
  have h := pow_le_card_proof_approx (Proof := Proof × Root) hc hnm hcm
    (fun pr h => V pr.1 pr.2 h) (by
      intro S hS
      obtain ⟨π, r, hcomp, hfp⟩ := huniv S hS
      exact ⟨(π, r), hcomp, hfp⟩)
  simpa only [Fintype.card_prod] using h

/-! ### Explicit refutations of constant-size universal Merkle proofs (§3.3, §3.4, Table 1) -/

/-- **Refutation of constant-size exact universal single-hash Merkle proofs**
(`paper.md:10,183,189,217`): for any constant bit-length bound `L` on proofs and `w` on roots,
once a depth-`d` tree has `2 ^ d > L + w` leaves (with `2 ^ (d + 1) ≤ Fintype.card Digest`), no
verifier `V : Proof → Root → Digest → Bool` can admit exact universal single-hash inclusion proofs
for all `2 ^ d`-leaf sets. -/
theorem no_constant_size_exact_universal_merkle_proof {Proof Root Digest : Type*} [Fintype Proof]
    [Fintype Root] [Fintype Digest] {L w d : ℕ}
    (hP : Fintype.card Proof ≤ 2 ^ L) (hR : Fintype.card Root ≤ 2 ^ w)
    (hD : 2 ^ (d + 1) ≤ Fintype.card Digest) (hbig : L + w < 2 ^ d) :
    ¬ ∃ V : Proof → Root → Digest → Bool,
        ∀ S : Finset Digest, S.card = 2 ^ d →
          ∃ (π : Proof) (r : Root), ∀ h : Digest, V π r h = true ↔ h ∈ S := by
  rintro ⟨V, huniv⟩
  have h1 : 2 ^ (2 ^ d) ≤ (Fintype.card Digest).choose (2 ^ d) := by
    have h2 : 2 * 2 ^ d ≤ Fintype.card Digest := by
      simpa only [pow_succ', two_mul] using hD
    calc 2 ^ (2 ^ d)
        = 2 ^ (2 ^ d) * (2 ^ d).choose (2 ^ d) := by rw [Nat.choose_self, mul_one]
      _ ≤ (2 * 2 ^ d).choose (2 ^ d) := pow_mul_choose_le_choose_mul 2 (2 ^ d) (2 ^ d) (by decide)
      _ ≤ (Fintype.card Digest).choose (2 ^ d) := Nat.choose_le_choose (2 ^ d) h2
  have h2 : (Fintype.card Digest).choose (2 ^ d) ≤ 2 ^ (L + w) :=
    calc (Fintype.card Digest).choose (2 ^ d)
        ≤ Fintype.card Proof * Fintype.card Root :=
          card_choose_le_card_proof_mul_root_exact V huniv
      _ ≤ 2 ^ L * 2 ^ w := Nat.mul_le_mul hP hR
      _ = 2 ^ (L + w) := (pow_add 2 L w).symm
  have hlt : 2 ^ (L + w) < 2 ^ (2 ^ d) := Nat.pow_lt_pow_right (by decide) hbig
  exact Nat.not_le_of_gt hlt (h1.trans h2)

/-- **Refutation of constant-size universal single-hash Merkle proofs even under 50% false-positive
tolerance** (`paper.md:10,183,189,217`): even allowing each proof to accept up to `m` digests with
`2 * m ≤ Fintype.card Digest` (a 50% false-positive allowance, vastly weaker than cryptographic
soundness), no constant proof size `L` with `L + w < 2 ^ d` can exist. -/
theorem no_constant_size_approx_universal_merkle_proof {Proof Root Digest : Type*} [Fintype Proof]
    [Fintype Root] [Fintype Digest] {L w d m : ℕ}
    (hP : Fintype.card Proof ≤ 2 ^ L) (hR : Fintype.card Root ≤ 2 ^ w)
    (hdm : 2 ^ d ≤ m) (hD : 2 * m ≤ Fintype.card Digest) (hbig : L + w < 2 ^ d) :
    ¬ ∃ V : Proof → Root → Digest → Bool,
        ∀ S : Finset Digest, S.card = 2 ^ d →
          ∃ (π : Proof) (r : Root), (∀ h ∈ S, V π r h = true) ∧
            (Finset.univ.filter fun h : Digest => V π r h = true).card ≤ m := by
  rintro ⟨V, huniv⟩
  have h1 : 2 ^ (2 ^ d) ≤ Fintype.card Proof * Fintype.card Root :=
    pow_le_card_proof_mul_root_approx (c := 2) (by decide) hdm hD V huniv
  have h2 : Fintype.card Proof * Fintype.card Root ≤ 2 ^ (L + w) := by
    calc Fintype.card Proof * Fintype.card Root
        ≤ 2 ^ L * 2 ^ w := Nat.mul_le_mul hP hR
      _ = 2 ^ (L + w) := (pow_add 2 L w).symm
  have hlt : 2 ^ (L + w) < 2 ^ (2 ^ d) := Nat.pow_lt_pow_right (by decide) hbig
  exact Nat.not_le_of_gt hlt (h1.trans h2)

/-- **Quantitative lower bound at the paper's own Section 3.1 benchmark scale** (`paper.md:92`):
for `n = 2 ^ 30` leaves and 256-bit hashes (`Fintype.card Digest = 2 ^ 256`,
`Fintype.card Root = 2 ^ 256`), any exact universal single-hash proof space satisfies
`2 ^ (226 * 2 ^ 30 - 256) ≤ Fintype.card Proof` (over `28 GiB` per proof). -/
theorem exact_universal_proof_paper_scale_lower_bound {Proof Root Digest : Type*} [Fintype Proof]
    [Fintype Root] [Fintype Digest]
    (hD : Fintype.card Digest = 2 ^ 256) (hR : Fintype.card Root = 2 ^ 256)
    (V : Proof → Root → Digest → Bool)
    (huniv : ∀ S : Finset Digest, S.card = 2 ^ 30 →
      ∃ (π : Proof) (r : Root), ∀ h : Digest, V π r h = true ↔ h ∈ S) :
    2 ^ (226 * 2 ^ 30 - 256) ≤ Fintype.card Proof := by
  have hdiv : (2 ^ 256 : ℕ) / 2 ^ 30 = 2 ^ 226 := by
    rw [show (256 : ℕ) = 226 + 30 by decide, pow_add, Nat.mul_div_cancel _ (Nat.two_pow_pos 30)]
  have hpow : (2 ^ 226) ^ (2 ^ 30) ≤ (2 ^ 256).choose (2 ^ 30) := by
    rw [← hdiv]
    exact div_pow_le_choose Nat.one_le_two_pow (Nat.pow_le_pow_right (by decide) (by decide))
  have hchoose : (2 ^ 256).choose (2 ^ 30) ≤ Fintype.card Proof * 2 ^ 256 := by
    have h0 := card_choose_le_card_proof_mul_root_exact V huniv
    rwa [hD, hR] at h0
  have hge256 : 256 ≤ 226 * 2 ^ 30 :=
    le_trans (by decide : 256 ≤ 226 * 2 ^ 1)
      (Nat.mul_le_mul_left 226 (Nat.pow_le_pow_right (by decide) (by decide)))
  have hcomb : 2 ^ (226 * 2 ^ 30 - 256) * 2 ^ 256 ≤ Fintype.card Proof * 2 ^ 256 := by
    calc 2 ^ (226 * 2 ^ 30 - 256) * 2 ^ 256
        = 2 ^ (226 * 2 ^ 30 - 256 + 256) := (pow_add 2 _ _).symm
      _ = 2 ^ (226 * 2 ^ 30) := by rw [Nat.sub_add_cancel hge256]
      _ = (2 ^ 226) ^ (2 ^ 30) := pow_mul 2 226 (2 ^ 30)
      _ ≤ (2 ^ 256).choose (2 ^ 30) := hpow
      _ ≤ Fintype.card Proof * 2 ^ 256 := hchoose
  exact Nat.le_of_mul_le_mul_right hcomb (Nat.two_pow_pos 256)

/-- **Standing-hypothesis non-vacuity witness for the Merkle universal lower bounds**: exhibits
concrete non-degenerate parameters (`w = 4`, `M = 16` distinct 4-bit blocks and digests, `d = 2`,
`n = 4` leaves, `L = 1`, `m = 8`) inhabiting all standing hypotheses of
`merkle_exact_universal_proof_lower_bound`, `no_constant_size_exact_universal_merkle_proof`, and
`no_constant_size_approx_universal_merkle_proof`. -/
theorem universal_lower_bound_nonvacuity :
    ∃ (H : List Bool → List Bool → List Bool) (k : List Bool)
      (blocks : Fin 16 → List Bool),
      (∀ x, (H k x).length = 4) ∧
      Function.Injective (fun i => H k (blocks i)) ∧
      Fintype.card (Fin 2) ≤ 2 ^ 1 ∧
      Fintype.card (Fin 4) ≤ 2 ^ 2 ∧
      2 ^ (2 + 1) ≤ Fintype.card (Fin 16) ∧
      1 + 2 < 2 ^ 2 ∧
      2 ^ 2 ≤ 8 ∧
      2 * 8 ≤ Fintype.card (Fin 16) := by
  let H : List Bool → List Bool → List Bool := fun _ x =>
    [x.headD false, x.tail.headD false, x.tail.tail.headD false, x.tail.tail.tail.headD false]
  let blocks : Fin 16 → List Bool := fun i =>
    [decide (i.1 % 2 = 1), decide ((i.1 / 2) % 2 = 1),
     decide ((i.1 / 4) % 2 = 1), decide ((i.1 / 8) % 2 = 1)]
  have hinj : Function.Injective (fun i => H [] (blocks i)) := by
    intro i j hEq
    simp only [H, blocks, List.headD_cons, List.tail_cons, List.cons.injEq, and_true] at hEq
    rcases hEq with ⟨h0, h1, h2, h3⟩
    have hb : ∀ a b : ℕ, decide (a % 2 = 1) = decide (b % 2 = 1) → a % 2 = b % 2 := by
      intro a b hab
      by_cases ha : a % 2 = 1 <;> by_cases hb' : b % 2 = 1 <;> simp_all
    have e0 := hb _ _ h0
    have e1 := hb _ _ h1
    have e2 := hb _ _ h2
    have e3 := hb _ _ h3
    ext
    omega
  exact ⟨H, [], blocks, fun _ => rfl, hinj, by decide, by decide, by decide, by decide, by decide,
    by decide⟩

end Papers.arxiv_2405_07941

end
