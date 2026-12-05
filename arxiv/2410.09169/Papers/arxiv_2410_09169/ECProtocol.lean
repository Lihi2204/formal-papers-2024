module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Kuznetsov, Emanuele Frontoni,
   Marco Arnesano, Kateryna Kuznetsova, "Efficient Zero-Knowledge Proofs for Set Membership in
   Blockchain-Based Sensor Networks: A Novel OR-Aggregation Approach", arXiv:2410.09169,
   https://arxiv.org/abs/2410.09169, DOI: https://doi.org/10.3390/jsan13060078. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import Papers.arxiv_2410_09169.Defs
import Mathlib.Tactic.Ring

/-!
# Section 4 (EC Variant): OR-Aggregation Protocol and Refutation of Theorem 3 (`arXiv:2410.09169`)

Formalization of the elliptic-curve OR-aggregation protocol specified in Section 4.1–4.3
(`paper.md:241-305`) and formal refutation of Theorem 3
(elliptic-curve variant, `paper.md:308-315`), together with an information-theoretic collision
impossibility theorem for the additive commitment `Y = ∑_{x ∈ S} x • g` underlying Theorem 2
(`paper.md:226-235`).

In Section 4.3, for a prime-order group `G` of prime order `q` with generator `g` and a finite
set `S ⊆ ZMod q`, Setup computes `Y = ∑ x ∈ S, x • g = (∑ x ∈ S, x) • g`, the prover holding
`x ∈ S` samples uniform `r : ZMod q`, sends `A = r • g`, receives challenge `c : ZMod q`, and
responds `t = r + c * x`, and the verifier checks `t • g = A + c • Y`. This is literally
Schnorr's Sigma protocol for the discrete logarithm of `Y` (the sum `∑ s ∈ S, s`), not for
membership `x ∈ S`. Consequently, for every prime-order group `G` of prime order `q` with
generator `g ≠ 0`:

1. **Completeness fails (`theorem_3_ec_completeness_false`)**: completeness holds iff `S.card ≤ 1`
   (`ecOrAgg_complete_iff_card_le_one`). Whenever `2 ≤ S.card`, honest members `x ∈ S` fail
   verification for every nonzero challenge `c ≠ 0`; for `q ≥ 3` and `S = {1, 2}`, *no* member of
   `S` passes verification for any `c ≠ 0` (`theorem_3_ec_two_elem_all_members_rejected`).
2. **Soundness fails (`theorem_3_ec_nonmember_forgery`, `theorem_3_ec_paper_extractor_fails`,
   `theorem_3_ec_no_universal_extractor`)**: whenever `∑ s ∈ S, s ∉ S` (e.g. `S = {1, 2}` for any
   odd prime `q ≥ 3`), the non-member `x* = ∑ s ∈ S, s ∉ S` produces accepting transcripts for
   every challenge `c` with probability 1, and the paper's extractor `(t - t') * (c - c')⁻¹`
   extracts `∑ s ∈ S, s ∉ S`. Moreover, no universal extractor works across nonempty sets.
3. **Special HVZK fails (`theorem_3_ec_specialHVZK_false`)**: whenever `2 ≤ S.card`, *no*
   simulator satisfies `SpecialHVZK` for set membership, because simulated transcripts must be
   accepting whereas honest transcripts for `x ≠ ∑ s ∈ S, s` and `c ≠ 0` are always rejected.
4. **Irreparability of additive commitment (`theorem_2_ec_additive_commitment_impossibility`)**:
   for any odd prime `q ≥ 3`, disjoint nonempty sets (such as `{1, 2}` and `{3}`, or `{1, 4}` and
   `{2, 3}` for `q ≥ 5`) produce the identical public parameter `Y = ecSetup g S`, so no
   `(Setup, Prove, Verify)` system with `setup = ecSetup g` can be both complete and sound.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ecSetup`: aggregated EC public parameter `Y = ∑ x ∈ S, x • g` (Section 4.2–4.3).
- `ecSetMembershipRel`: set-membership witness relation `x ∈ S ∧ Y = ecSetup g S`.
- `ecOrAggProtocol`, `ecOrAggSimulate`, `ecOrAggExtract`: exact Section 4.3–4.4 EC protocol,
  simulator, and extractor via `Cslib.Crypto.Protocols.SigmaProtocol.schnorr`.

## Main results

- `ecOrAgg_honest_accepts_iff`, `ecOrAgg_complete_iff_card_le_one`: exact acceptance and
  completeness characterizations.
- `theorem_3_ec_completeness_false`, `theorem_3_ec_two_elem_all_members_rejected`:
  refutations of Theorem 3(1b).
- `theorem_3_ec_nonmember_forgery`, `theorem_3_ec_nonmember_forgery_odd_prime`,
  `theorem_3_ec_paper_extractor_fails`, `theorem_3_ec_no_universal_extractor`:
  refutations of Theorem 3(2b).
- `theorem_3_ec_specialHVZK_false`: refutation of Theorem 3(3b) against every simulator.
- `theorem_2_ec_additive_commitment_impossibility`: collision impossibility for `ecSetup`.
- `ecOrAgg_complete_sumRel`, `ecOrAgg_specialSoundness_sumRel`, `ecOrAgg_specialHVZK_sumRel`:
  the valid Schnorr discrete-log core of Section 4.3 (which coincides with set membership on
  singletons `S = {x}`).
-/

public section

namespace Papers.arxiv_2410_09169

open Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability

section ECSetup

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G]

/-- Elliptic-curve OR-aggregation Setup (`paper.md:254-257, 272-276`): given base point `g : G`
of prime order `q` and finite set `S : Finset (ZMod q)`, computes `Y = ∑ x ∈ S, x • g`. -/
def ecSetup (g : G) (S : Finset (ZMod q)) : G :=
  ∑ x ∈ S, x • g

/-- The aggregated EC commitment equals the scalar multiple of the set sum:
`ecSetup g S = (∑ x ∈ S, x) • g`. -/
theorem ecSetup_eq_sum_smul (g : G) (S : Finset (ZMod q)) :
    ecSetup g S = (∑ x ∈ S, x) • g := by
  rw [ecSetup, Finset.sum_smul]

/-- The set-membership witness relation for the Section 4.3 EC protocol on a set `S`:
`x` is a valid witness for public parameter `Y` iff `x ∈ S` and `Y = ecSetup g S`. -/
def ecSetMembershipRel (g : G) (S : Finset (ZMod q)) (x : ZMod q) (Y : G) : Prop :=
  x ∈ S ∧ Y = ecSetup g S

/-- Characterization of `ecSetMembershipRel`. -/
theorem ecSetMembershipRel_iff (g : G) (S : Finset (ZMod q)) (x : ZMod q) (Y : G) :
    ecSetMembershipRel g S x Y ↔ x ∈ S ∧ Y = ecSetup g S :=
  Iff.rfl

private theorem smul_eq_smul_iff_of_ne_zero {g : G} (hg : g ≠ 0) (a b : ZMod q) :
    a • g = b • g ↔ a = b := by
  constructor
  · intro h
    have hsub : (a - b) • g = 0 := by rw [sub_smul, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg)
  · intro h
    rw [h]

private lemma zmod_one_ne_two_of_three_le (hq : 3 ≤ q) : (1 : ZMod q) ≠ 2 := by
  intro h
  have h0 : ((1 : ℕ) : ZMod q) = 0 := by
    have hsub : (2 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h.symm
    have h1 : (2 : ZMod q) - 1 = 1 := by ring
    simpa only [Nat.cast_one, h1] using hsub
  have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h0
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)

private lemma zmod_three_ne_one_of_three_le (hq : 3 ≤ q) : (3 : ZMod q) ≠ 1 := by
  intro h
  have h0 : ((2 : ℕ) : ZMod q) = 0 := by
    have hsub : (3 : ZMod q) - 1 = 0 := sub_eq_zero.mpr h
    have h2 : (3 : ZMod q) - 1 = ((2 : ℕ) : ZMod q) := by norm_num
    rw [← h2]
    exact hsub
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
  exact absurd (Nat.le_of_dvd (by decide) hdvd) (by omega)

private lemma zmod_three_ne_two_of_three_le (hq : 3 ≤ q) : (3 : ZMod q) ≠ 2 := by
  intro h
  have h0 : ((1 : ℕ) : ZMod q) = 0 := by
    have hsub : (3 : ZMod q) - 2 = 0 := sub_eq_zero.mpr h
    have h1 : (3 : ZMod q) - 2 = ((1 : ℕ) : ZMod q) := by norm_num
    rw [← h1]
    exact hsub
  have hdvd : q ∣ 1 := (ZMod.natCast_eq_zero_iff 1 q).mp h0
  exact absurd (Nat.le_of_dvd Nat.one_pos hdvd) (by omega)

/-- **Additive EC commitment collision on disjoint nonempty sets (`q ≥ 3`)**:
for any odd prime `q ≥ 3`, the disjoint nonempty sets `S₁ = {1, 2}` and `S₂ = {3}` yield
identical public parameters `ecSetup g S₁ = ecSetup g S₂`, so *no* set membership proof system
using `setup = ecSetup g` can be simultaneously complete and non-member sound. -/
theorem theorem_2_ec_additive_commitment_impossibility {Proof : Type*} (g : G) (hq : 3 ≤ q)
    (sys : SetMembershipProofSystem (ZMod q) G Proof) (hsetup_fn : sys.setup = ecSetup g) :
    ¬ (sys.Complete ∧ ∀ S : Finset (ZMod q), S.Nonempty → sys.SoundAgainstProveOn S) := by
  rintro ⟨hcomp, hsound⟩
  let S₁ : Finset (ZMod q) := {1, 2}
  let S₂ : Finset (ZMod q) := {3}
  have h12 : (1 : ZMod q) ≠ 2 := zmod_one_ne_two_of_three_le hq
  have hcol : sys.setup S₁ = sys.setup S₂ := by
    rw [hsetup_fn, ecSetup_eq_sum_smul, ecSetup_eq_sum_smul]
    simp only [S₁, S₂, Finset.sum_pair h12, Finset.sum_singleton]
    norm_num
  have h3not : (3 : ZMod q) ∉ S₁ := by
    simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zmod_three_ne_one_of_three_le hq, zmod_three_ne_two_of_three_le hq⟩
  exact sys.not_soundAgainstProveOn_of_setup_eq hcol (Finset.mem_singleton_self 3) h3not
    (hcomp.on S₂) (hsound S₁ (Finset.insert_nonempty 1 {2}))

/-- **Equal-cardinality collision of `ecSetup` on disjoint 2-element sets (`q ≥ 5`)**:
even restricting to sets of the same cardinality `|S₁| = |S₂| = 2`, the disjoint sets
`S₁ = {1, 4}` and `S₂ = {2, 3}` produce identical public parameters `ecSetup g S₁ = ecSetup g S₂`.
-/
theorem ecSetup_disjoint_pair_collision (g : G) (hq : 5 ≤ q) :
    let S₁ : Finset (ZMod q) := {1, 4}
    let S₂ : Finset (ZMod q) := {2, 3}
    S₁.card = 2 ∧ S₂.card = 2 ∧ Disjoint S₁ S₂ ∧ ecSetup g S₁ = ecSetup g S₂ := by
  intro S₁ S₂
  have hne : ∀ a b : ℕ, a < b → b < 5 → (a : ZMod q) ≠ (b : ZMod q) := by
    intro a b hab hb heq
    have h0 : ((b - a : ℕ) : ZMod q) = 0 := by
      have hsub : ((b : ZMod q) - (a : ZMod q)) = 0 := sub_eq_zero.mpr heq.symm
      rwa [← Nat.cast_sub (le_of_lt hab)] at hsub
    have hdvd : q ∣ b - a := (ZMod.natCast_eq_zero_iff (b - a) q).mp h0
    exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have h14 : (1 : ZMod q) ≠ 4 := by simpa using hne 1 4 (by omega) (by omega)
  have h23 : (2 : ZMod q) ≠ 3 := by simpa using hne 2 3 (by omega) (by omega)
  have h12 : (1 : ZMod q) ≠ 2 := by simpa using hne 1 2 (by omega) (by omega)
  have h13 : (1 : ZMod q) ≠ 3 := by simpa using hne 1 3 (by omega) (by omega)
  have h24 : (2 : ZMod q) ≠ 4 := by simpa using hne 2 4 (by omega) (by omega)
  have h34 : (3 : ZMod q) ≠ 4 := by simpa using hne 3 4 (by omega) (by omega)
  refine ⟨Finset.card_pair h14, Finset.card_pair h23, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [S₁, S₂, Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h
    · exact h12 h
    · exact h13 h
    · exact h24 h.symm
    · exact h34 h.symm
  · rw [ecSetup_eq_sum_smul, ecSetup_eq_sum_smul, Finset.sum_pair h14, Finset.sum_pair h23]
    congr 1
    norm_num

end ECSetup

section ECExtract

/-- The Section 4.4(2b) EC extractor (`paper.md:313`): given two transcripts `(A, c, t)` and
`(A, c', t')`, outputs `(t - t') * (c - c')⁻¹` in `ZMod q`. -/
def ecOrAggExtract (q : ℕ) {G : Type} :
    G → G → ZMod q → ZMod q → ZMod q → ZMod q → ZMod q :=
  SigmaProtocol.linearExtract (Function.Embedding.refl (ZMod q))

/-- The paper's extractor formula equals `(t - t') * (c - c')⁻¹` (`paper.md:313`). -/
theorem ecOrAggExtract_eq (q : ℕ) {G : Type} (Y A : G) (c t c' t' : ZMod q) :
    ecOrAggExtract q Y A c t c' t' = (t - t') * (c - c')⁻¹ := by
  simp only [ecOrAggExtract, linearExtract, Function.Embedding.refl_apply, smul_eq_mul, mul_comm]

/-- The Section 4.3 EC-based OR-aggregation Sigma protocol (`paper.md:288-304`):
samples uniform `r : ZMod q`, commits `A = r • g`, responds `t = r + c * x`, and verifies
`t • g = A + c • Y`. This coincides identically with
`Cslib.Crypto.Protocols.SigmaProtocol.schnorr (Function.Embedding.refl (ZMod q)) g`. -/
noncomputable def ecOrAggProtocol (q : ℕ) [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] (g : G) :
    SigmaProtocol (ZMod q) G G (ZMod q) (ZMod q) :=
  SigmaProtocol.schnorr (Function.Embedding.refl (ZMod q)) g

/-- The Section 4.4(3b) EC simulator (`paper.md:314`): samples uniform `t : ZMod q` and outputs
`(t • g - c • Y, t)`. -/
noncomputable def ecOrAggSimulate (q : ℕ) [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] (g : G) : G → ZMod q → PMF (G × ZMod q) :=
  SigmaProtocol.linearSimulate
    (fun _ ↦ LinearMap.toSpanSingleton (ZMod q) G g) id (Function.Embedding.refl (ZMod q))

end ECExtract

section ECProtocolDefs

variable {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]

/-- Acceptance characterization of `ecOrAggProtocol` (`paper.md:304`): `t • g = A + c • Y`. -/
theorem ecOrAggProtocol_accepts_iff (g : G) {Y A : G} {c t : ZMod q} :
    (ecOrAggProtocol q g).Accepts Y A c t ↔ t • g = A + c • Y := by
  simp only [ecOrAggProtocol, schnorr_accepts_iff, Function.Embedding.refl_apply]

/-- Honest transcript distribution of `ecOrAggProtocol` (`paper.md:290-293`):
samples uniform `r : ZMod q` and emits `(r • g, r + c * x)`. -/
theorem ecOrAggProtocol_transcript (g : G) (x : ZMod q) (Y : G) (c : ZMod q) :
    (ecOrAggProtocol q g).transcript x Y c =
      (PMF.uniformOfFintype (ZMod q)).map fun r ↦ (r • g, r + c * x) := by
  simp only [ecOrAggProtocol, schnorr, linear_transcript, LinearMap.toSpanSingleton_apply,
    Function.Embedding.refl_apply, smul_eq_mul]

/-! ### Exact Acceptance and Completeness Characterization -/

/-- Exact acceptance criterion for an honest Section 4.3 EC prover (`paper.md:288-304`):
given `g ≠ 0` in a `ZMod q`-module (`q` prime), the honest transcript `(r • g, c, r + c * x)`
passes `t • g = A + c • ecSetup g S` iff `c = 0` or `x = ∑ s ∈ S, s`. -/
theorem ecOrAgg_honest_accepts_iff {g : G} (hg : g ≠ 0) (S : Finset (ZMod q))
    (x r c : ZMod q) :
    (ecOrAggProtocol q g).Accepts (ecSetup g S) (r • g) c (r + c * x) ↔
      c = 0 ∨ x = ∑ s ∈ S, s := by
  rw [ecOrAggProtocol_accepts_iff, ecSetup_eq_sum_smul, add_smul, mul_smul, smul_smul,
    add_right_inj, ← mul_smul, smul_eq_smul_iff_of_ne_zero hg]
  constructor
  · intro h
    have hsub : c * (x - ∑ s ∈ S, s) = 0 := by rw [mul_sub, h, sub_self]
    rcases mul_eq_zero.mp hsub with hc | hx
    · exact Or.inl hc
    · exact Or.inr (sub_eq_zero.mp hx)
  · rintro (rfl | rfl) <;> ring

/-- **Exact completeness dichotomy for Section 4.3 EC protocol**:
completeness for set membership in `S` holds iff `S.card ≤ 1`. -/
theorem ecOrAgg_complete_iff_card_le_one {g : G} (hg : g ≠ 0) (S : Finset (ZMod q)) :
    (ecOrAggProtocol q g).Complete (ecSetMembershipRel g S) ↔ S.card ≤ 1 := by
  constructor
  · intro hcomp
    by_contra hgt
    have h2 : 1 < S.card := Nat.lt_of_not_ge hgt
    obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp h2
    have hsum_ne : x₁ ≠ ∑ s ∈ S, s ∨ x₂ ≠ ∑ s ∈ S, s := by
      by_cases h1 : x₁ = ∑ s ∈ S, s
      · right
        intro h2eq
        exact hne (h1.trans h2eq.symm)
      · exact Or.inl h1
    have hmem_zero : ((0 : ZMod q) • g, (0 : ZMod q) + 1 * x₁) ∈
        ((ecOrAggProtocol q g).transcript x₁ (ecSetup g S) 1).support := by
      rw [ecOrAggProtocol_transcript, PMF.mem_support_map_iff]
      exact ⟨0, by simp, rfl⟩
    have hmem_zero₂ : ((0 : ZMod q) • g, (0 : ZMod q) + 1 * x₂) ∈
        ((ecOrAggProtocol q g).transcript x₂ (ecSetup g S) 1).support := by
      rw [ecOrAggProtocol_transcript, PMF.mem_support_map_iff]
      exact ⟨0, by simp, rfl⟩
    rcases hsum_ne with hneq | hneq
    · have hacc := hcomp x₁ (ecSetup g S) ⟨hx₁, rfl⟩ 1 _ hmem_zero
      rw [ecOrAgg_honest_accepts_iff hg] at hacc
      exact hacc.elim one_ne_zero hneq
    · have hacc := hcomp x₂ (ecSetup g S) ⟨hx₂, rfl⟩ 1 _ hmem_zero₂
      rw [ecOrAgg_honest_accepts_iff hg] at hacc
      exact hacc.elim one_ne_zero hneq
  · intro hcard x Y hxy c tz htz
    rw [ecSetMembershipRel_iff] at hxy
    obtain ⟨hx, rfl⟩ := hxy
    rw [ecOrAggProtocol_transcript, PMF.mem_support_map_iff] at htz
    obtain ⟨r, -, rfl⟩ := htz
    have hsub : S ⊆ {x} := fun y hy ↦
      Finset.mem_singleton.mpr (Finset.card_le_one.mp hcard y hy x hx)
    have hS : S = {x} := Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)
    rw [ecOrAgg_honest_accepts_iff hg, hS, Finset.sum_singleton]
    exact Or.inr rfl

/-! ### Refutations of Theorem 3 (EC Variant, `paper.md:308-315`) -/

/-- **Refutation of Theorem 3(1b) (EC Completeness)** (`paper.md:308, 312`):
for every prime `q`, every prime-order group `G` (`ZMod q`-module) with generator `g ≠ 0`, and
every set `S` of size `|S| ≥ 2`, the Section 4.3 EC OR-aggregation protocol is *not* complete
for set membership in `S`. -/
theorem theorem_3_ec_completeness_false {g : G} (hg : g ≠ 0) {S : Finset (ZMod q)}
    (hcard : 2 ≤ S.card) :
    ¬ (ecOrAggProtocol q g).Complete (ecSetMembershipRel g S) := by
  rw [ecOrAgg_complete_iff_card_le_one hg]
  omega

/-- **Total rejection of all honest members on `S = {1, 2}`** (`paper.md:308, 312`):
for every odd prime `q ≥ 3` and `S = {1, 2} ⊆ ZMod q`, `S.card = 2` and for *every* member
`x ∈ S` and *every* nonzero challenge `c ≠ 0`, every honest transcript is rejected by the
Section 4.3 verifier. -/
theorem theorem_3_ec_two_elem_all_members_rejected {g : G} (hg : g ≠ 0) (hq : 3 ≤ q) :
    let S : Finset (ZMod q) := {1, 2}
    S.card = 2 ∧
      ∀ x ∈ S, ∀ c : ZMod q, c ≠ 0 →
        ∀ tz ∈ ((ecOrAggProtocol q g).transcript x (ecSetup g S) c).support,
          ¬ (ecOrAggProtocol q g).Accepts (ecSetup g S) tz.1 c tz.2 := by
  intro S
  have h12 : (1 : ZMod q) ≠ 2 := zmod_one_ne_two_of_three_le hq
  have hsum : ∑ s ∈ S, s = 3 := by
    simp only [S, Finset.sum_pair h12]
    norm_num
  refine ⟨Finset.card_pair h12, fun x hx c hc tz htz ↦ ?_⟩
  rw [ecOrAggProtocol_transcript, PMF.mem_support_map_iff] at htz
  obtain ⟨r, -, rfl⟩ := htz
  rw [ecOrAgg_honest_accepts_iff hg, hsum]
  rintro (rfl | rfl)
  · exact hc rfl
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h31 | h32
    · exact zmod_three_ne_one_of_three_le hq h31
    · exact zmod_three_ne_two_of_three_le hq h32

/-- **Refutation of Theorem 3(2b) (EC Soundness — deterministic non-member forgery)**
(`paper.md:308, 313`): whenever the set sum `x* = ∑ s ∈ S, s` does not belong to `S`, running the
Section 4.3 prover with `x* ∉ S` produces accepting transcripts for *every* challenge `c` with
probability 1, without solving any discrete logarithm problem. -/
theorem theorem_3_ec_nonmember_forgery (g : G) {S : Finset (ZMod q)}
    (hsum : (∑ s ∈ S, s) ∉ S) :
    let xStar : ZMod q := ∑ s ∈ S, s
    xStar ∉ S ∧
      ∀ c : ZMod q, ∀ tz ∈ ((ecOrAggProtocol q g).transcript xStar (ecSetup g S) c).support,
        (ecOrAggProtocol q g).Accepts (ecSetup g S) tz.1 c tz.2 := by
  refine ⟨hsum, fun c tz htz ↦ ?_⟩
  rw [ecOrAggProtocol_transcript, PMF.mem_support_map_iff] at htz
  obtain ⟨r, -, rfl⟩ := htz
  rw [ecOrAggProtocol_accepts_iff, ecSetup_eq_sum_smul, add_smul, mul_smul]

/-- **Concrete odd-prime non-member forgery on `S = {1, 2}`** (`paper.md:308, 313`):
for every odd prime `q ≥ 3`, `S = {1, 2}` has `3 ∉ S`, yet `x* = 3` produces accepting
transcripts for every challenge `c` under `ecOrAggProtocol q g`. -/
theorem theorem_3_ec_nonmember_forgery_odd_prime (g : G) (hq : 3 ≤ q) :
    let S : Finset (ZMod q) := {1, 2}
    (3 : ZMod q) ∉ S ∧
      ∀ c : ZMod q, ∀ tz ∈ ((ecOrAggProtocol q g).transcript 3 (ecSetup g S) c).support,
        (ecOrAggProtocol q g).Accepts (ecSetup g S) tz.1 c tz.2 := by
  intro S
  have h12 : (1 : ZMod q) ≠ 2 := zmod_one_ne_two_of_three_le hq
  have hsum : ∑ s ∈ S, s = 3 := by
    simp only [S, Finset.sum_pair h12]
    norm_num
  have h3not : (3 : ZMod q) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨zmod_three_ne_one_of_three_le hq, zmod_three_ne_two_of_three_le hq⟩
  rw [← hsum] at h3not ⊢
  exact theorem_3_ec_nonmember_forgery g h3not

/-- **Refutation of Theorem 3(2b) (paper's EC extractor fails)** (`paper.md:313`):
whenever `∑ s ∈ S, s ∉ S`, the paper's extractor `ecOrAggExtract` fails special soundness for
`ecSetMembershipRel g S` because it extracts `∑ s ∈ S, s ∉ S` from two accepting transcripts. -/
theorem theorem_3_ec_paper_extractor_fails (g : G) {S : Finset (ZMod q)}
    (hsum : (∑ s ∈ S, s) ∉ S) :
    ¬ (ecOrAggProtocol q g).SpecialSoundness (ecSetMembershipRel g S) (ecOrAggExtract q) := by
  intro hss
  have hacc0 : (ecOrAggProtocol q g).Accepts (ecSetup g S) 0 0 0 := by
    rw [ecOrAggProtocol_accepts_iff]
    simp
  have hacc1 : (ecOrAggProtocol q g).Accepts (ecSetup g S) 0 1 (∑ s ∈ S, s) := by
    rw [ecOrAggProtocol_accepts_iff, ecSetup_eq_sum_smul]
    simp
  have hrel := hss (ecSetup g S) 0 0 0 1 (∑ s ∈ S, s) zero_ne_one hacc0 hacc1
  have hext : ecOrAggExtract q (ecSetup g S) 0 0 0 1 (∑ s ∈ S, s) = ∑ s ∈ S, s := by
    rw [ecOrAggExtract_eq]
    simp
  rw [ecSetMembershipRel_iff, hext] at hrel
  exact hsum hrel.1

/-- **Refutation of Theorem 3(2b) (no universal EC extractor across nonempty sets)**
(`paper.md:308, 313`): for any odd prime `q ≥ 3`, no extractor `ext` can satisfy special
soundness for `ecSetMembershipRel g S` across all nonempty finite sets `S` (even restricting to
the disjoint pair `S₁ = {1, 2}` and `S₂ = {3}`). -/
theorem theorem_3_ec_no_universal_extractor (g : G) (hq : 3 ≤ q) :
    ∀ ext : G → G → ZMod q → ZMod q → ZMod q → ZMod q → ZMod q,
      ¬ (∀ S : Finset (ZMod q), S.Nonempty →
        (ecOrAggProtocol q g).SpecialSoundness (ecSetMembershipRel g S) ext) := by
  intro ext hall
  let S₁ : Finset (ZMod q) := {1, 2}
  let S₂ : Finset (ZMod q) := {3}
  have h12 : (1 : ZMod q) ≠ 2 := zmod_one_ne_two_of_three_le hq
  have hsetup : ecSetup g S₁ = ecSetup g S₂ := by
    rw [ecSetup_eq_sum_smul, ecSetup_eq_sum_smul]
    simp only [S₁, S₂, Finset.sum_pair h12, Finset.sum_singleton]
    norm_num
  have hacc0 : (ecOrAggProtocol q g).Accepts (ecSetup g S₁) 0 0 0 := by
    rw [ecOrAggProtocol_accepts_iff]
    simp
  have hacc1 : (ecOrAggProtocol q g).Accepts (ecSetup g S₁) 0 1 3 := by
    rw [ecOrAggProtocol_accepts_iff, hsetup, ecSetup_eq_sum_smul]
    simp [S₂]
  have h1 := hall S₁ (Finset.insert_nonempty 1 {2}) (ecSetup g S₁) 0 0 0 1 3 zero_ne_one
    hacc0 hacc1
  have h2 := hall S₂ (Finset.singleton_nonempty 3) (ecSetup g S₂) 0 0 0 1 3 zero_ne_one
    (hsetup ▸ hacc0) (hsetup ▸ hacc1)
  rw [ecSetMembershipRel_iff] at h1 h2
  rw [← hsetup] at h2
  have heq3 : ext (ecSetup g S₁) 0 0 0 1 3 = 3 := Finset.mem_singleton.mp h2.1
  rw [heq3] at h1
  simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at h1
  exact h1.1.elim (zmod_three_ne_one_of_three_le hq) (zmod_three_ne_two_of_three_le hq)

/-- **Refutation of Theorem 3(3b) (EC Special HVZK fails for EVERY simulator)**
(`paper.md:308, 314`): for every prime `q`, every prime-order group `G` with generator `g ≠ 0`,
and every set `S` of size `|S| ≥ 2`, *no* simulator `sim` can satisfy `SpecialHVZK` for
`ecOrAggProtocol q g` and `ecSetMembershipRel g S`. -/
theorem theorem_3_ec_specialHVZK_false {g : G} (hg : g ≠ 0) {S : Finset (ZMod q)}
    (hcard : 2 ≤ S.card) (sim : G → ZMod q → PMF (G × ZMod q)) :
    ¬ (ecOrAggProtocol q g).SpecialHVZK (ecSetMembershipRel g S) sim := by
  intro hzk
  have hcomp : (ecOrAggProtocol q g).Complete (ecSetMembershipRel g S) := by
    intro x Y hxy c tz htz
    rw [← hzk.transcript_eq x Y hxy c] at htz
    exact hzk.accepts Y c tz htz
  exact theorem_3_ec_completeness_false hg hcard hcomp

/-! ### Valid Schnorr Core of Section 4.3 (Sum Relation and Singleton Sets) -/

/-- The Section 4.3 EC protocol IS complete for the Schnorr discrete-logarithm relation
`w • g = Y` (i.e., knowledge of the set sum `∑ s ∈ S, s`, not set membership). -/
theorem ecOrAgg_complete_sumRel (g : G) :
    (ecOrAggProtocol q g).Complete (fun (w : ZMod q) Y ↦ w • g = Y) :=
  SigmaProtocol.schnorr_complete

/-- The Section 4.3 EC protocol IS special-sound for the Schnorr discrete-logarithm relation
`w • g = Y`, with extractor `ecOrAggExtract q`. -/
theorem ecOrAgg_specialSoundness_sumRel (g : G) :
    (ecOrAggProtocol q g).SpecialSoundness (fun (w : ZMod q) Y ↦ w • g = Y)
      (ecOrAggExtract q) :=
  SigmaProtocol.schnorr_specialSoundness

/-- The Section 4.3 EC protocol IS special HVZK for the Schnorr discrete-logarithm relation
`w • g = Y`, with simulator `ecOrAggSimulate q g`. -/
theorem ecOrAgg_specialHVZK_sumRel (g : G) :
    (ecOrAggProtocol q g).SpecialHVZK (fun (w : ZMod q) Y ↦ w • g = Y)
      (ecOrAggSimulate q g) :=
  SigmaProtocol.schnorr_specialHVZK

/-- On a singleton set `S = {x₀}`, `ecSetMembershipRel g {x₀}` coincides with Schnorr's
discrete-logarithm relation at `Y = x₀ • g`, so completeness holds. -/
theorem ecOrAgg_singleton_complete (g : G) (x₀ : ZMod q) :
    (ecOrAggProtocol q g).Complete (ecSetMembershipRel g {x₀}) := by
  refine (ecOrAgg_complete_sumRel (q := q) g).mono fun x Y hxy ↦ ?_
  rw [ecSetMembershipRel_iff, Finset.mem_singleton] at hxy
  rw [hxy.2, hxy.1, ecSetup, Finset.sum_singleton]

/-- Special HVZK of `ecOrAggProtocol` holds on a singleton set `S = {x₀}`. -/
theorem ecOrAgg_singleton_specialHVZK (g : G) (x₀ : ZMod q) :
    (ecOrAggProtocol q g).SpecialHVZK (ecSetMembershipRel g {x₀}) (ecOrAggSimulate q g) := by
  refine (ecOrAgg_specialHVZK_sumRel (q := q) g).mono fun x Y hxy ↦ ?_
  rw [ecSetMembershipRel_iff, Finset.mem_singleton] at hxy
  rw [hxy.2, hxy.1, ecSetup, Finset.sum_singleton]

end ECProtocolDefs

end Papers.arxiv_2410_09169
