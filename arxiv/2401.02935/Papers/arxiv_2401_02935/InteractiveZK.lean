module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armando B. Cruz, "Towards a zk-SNARK compiler
   for Wolfram language", arXiv:2401.02935, https://arxiv.org/abs/2401.02935. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Computability.Complexity.CookLevin.Completeness
public import CslibFrontier.Computability.Complexity.Problems.ThreeSAT
public import CslibFrontier.Logics.Propositional.CNF
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Rat.Defs
public import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Interactive Zero-Knowledge Proofs and Arbitrary Computation Reductions

This module formalizes the interactive zero-knowledge proof protocol and NP-completeness
reductions described in Section 1 (`main.tex:69-116`, Table 1) of Armando B. Cruz,
*Towards a zk-SNARK compiler for Wolfram language* (`arXiv:2401.02935`).

## Main definitions

* `Papers.arxiv_2401_02935.InteractiveProtocol`: a 3-move interactive proof system with
  commitment, challenge, response, and verification predicate, together with `Complete`,
  `SpecialSoundness`, and `parallelRepetition`.
* `Papers.arxiv_2401_02935.isomorphismProtocol`: the 3-step interactive isomorphism protocol
  (`main.tex:78-90`) with binary challenge space `Bool`.
* `Papers.arxiv_2401_02935.IsHamiltonianOrdering` and
  `Papers.arxiv_2401_02935.hamiltonianProtocol`: instantiation for the `HamiltonianCycle`
  problem ciphered by graph isomorphisms (`main.tex:101`, Table 1).
* `Papers.arxiv_2401_02935.SignedPerm`, `Papers.arxiv_2401_02935.ThreeSATBlock`, and
  `Papers.arxiv_2401_02935.threeSATProtocol`: instantiation for the 3-SAT problem ciphered
  by clause permutations, variable permutations, and literal sign flips (`main.tex:103`, Table 1).

## Main results

* `Papers.arxiv_2401_02935.isomorphismProtocol_complete`,
  `Papers.arxiv_2401_02935.isomorphismProtocol_specialSoundness`, and
  `Papers.arxiv_2401_02935.isomorphismProtocol_revealIso_independent_of_witness`: completeness,
  2-challenge witness extraction (`main.tex:86`), and witness-independence of reveal-isomorphism
  transcripts.
* `Papers.arxiv_2401_02935.cheating_accept_prob_le_half` and
  `Papers.arxiv_2401_02935.parallelRepetition_cheating_accept_prob_le`: single-round cheating
  probability at most `1/2` and `k`-round parallel repetition cheating probability at most
  `(1/2)^k` (`main.tex:89`).
* `Papers.arxiv_2401_02935.cook_levin_sat_npComplete`,
  `Papers.arxiv_2401_02935.threeSAT_npComplete`, and
  `Papers.arxiv_2401_02935.boolean_circuit_to_threeSAT`: recalls of Cook–Levin NP-completeness
  and Boolean-circuit-to-3-SAT Tseitin compilation (`main.tex:112-115`).
-/

public section

namespace Papers.arxiv_2401_02935

/-! ### Section 1.1: 3-Move Interactive Proof Systems and Isomorphism Protocol -/

/-- A 3-move interactive proof protocol (commit, challenge, respond, verify) with witness type
`W`, statement type `Y`, commitment type `T`, challenge type `C`, response type `Z`, and prover
randomness type `Rnd` (`main.tex:78-90`). -/
@[ext] structure InteractiveProtocol (W Y T C Z Rnd : Type*) where
  /-- Prover's Step 1 commitment from witness `x`, statement `y`, and randomness `r`. -/
  commit : W → Y → Rnd → T
  /-- Prover's Step 3 response to challenge `c` using randomness `r`. -/
  respond : W → Y → Rnd → C → Z
  /-- Verifier's Boolean acceptance decision on `(statement, commitment, challenge, response)`. -/
  verify : Y → T → C → Z → Bool

namespace InteractiveProtocol

variable {W Y T C Z Rnd : Type*}

/-- Acceptance proposition: `P.verify y t c z = true`. -/
def Accepts (P : InteractiveProtocol W Y T C Z Rnd) (y : Y) (t : T) (c : C) (z : Z) : Prop :=
  P.verify y t c z = true

/-- Decidability of `InteractiveProtocol.Accepts`. -/
instance instDecidableAccepts (P : InteractiveProtocol W Y T C Z Rnd)
    (y : Y) (t : T) (c : C) (z : Z) : Decidable (P.Accepts y t c z) :=
  inferInstanceAs (Decidable (P.verify y t c z = true))

/-- Completeness: an honest prover holding a witness `R x y` is accepted on every randomness `r`
and every challenge `c`. -/
def Complete (P : InteractiveProtocol W Y T C Z Rnd) (R : W → Y → Prop) : Prop :=
  ∀ x y, R x y → ∀ r c, P.Accepts y (P.commit x y r) c (P.respond x y r c)

/-- Special soundness: two accepting transcripts for the same commitment `t` and distinct
challenges `c ≠ c'` allow `extract` to recover a valid witness for `y`. -/
def SpecialSoundness (P : InteractiveProtocol W Y T C Z Rnd) (R : W → Y → Prop)
    (extract : Y → T → C → Z → C → Z → W) : Prop :=
  ∀ ⦃y t c z c' z'⦄, c ≠ c' → P.Accepts y t c z → P.Accepts y t c' z' →
    R (extract y t c z c' z') y

/-- `k`-fold parallel repetition of a 3-move interactive protocol (`main.tex:89`). -/
def parallelRepetition (P : InteractiveProtocol W Y T C Z Rnd) (k : ℕ) :
    InteractiveProtocol W Y (Fin k → T) (Fin k → C) (Fin k → Z) (Fin k → Rnd) where
  commit x y r i := P.commit x y (r i)
  respond x y r c i := P.respond x y (r i) (c i)
  verify y t c z := decide (∀ i : Fin k, P.verify y (t i) (c i) (z i) = true)

/-- Acceptance characterization of `parallelRepetition`. -/
theorem parallelRepetition_accepts_iff (P : InteractiveProtocol W Y T C Z Rnd) (k : ℕ)
    (y : Y) (t : Fin k → T) (c : Fin k → C) (z : Fin k → Z) :
    (P.parallelRepetition k).Accepts y t c z ↔ ∀ i : Fin k, P.Accepts y (t i) (c i) (z i) := by
  change decide (∀ i : Fin k, P.verify y (t i) (c i) (z i) = true) = true ↔ _
  simp [Accepts]

/-- Parallel repetition preserves completeness. -/
theorem parallelRepetition_complete {P : InteractiveProtocol W Y T C Z Rnd}
    {R : W → Y → Prop} (hcomp : P.Complete R) (k : ℕ) :
    (P.parallelRepetition k).Complete R := by
  intro x y hxy r c
  rw [parallelRepetition_accepts_iff]
  exact fun i ↦ hcomp x y hxy (r i) (c i)

end InteractiveProtocol

section IsomorphismProtocol

variable {G X Y : Type*} [Group G] [DecidableEq Y] [MulAction G X] [MulAction G Y]

/-- The 3-step interactive isomorphism protocol (`main.tex:78-90`):
Step 1 commits to `g • y`; Step 2 chooses challenge `false` (reveal `g`) or `true` (reveal
`g • x`); Step 3 verifies `g • y = y'` or `R x' y'`. -/
def isomorphismProtocol (R : X → Y → Prop) [DecidableRel R] :
    InteractiveProtocol X Y Y Bool (G ⊕ X) G where
  commit _ y g := g • y
  respond x _ g c := if c then Sum.inr (g • x) else Sum.inl g
  verify y y' c z :=
    match c, z with
    | false, Sum.inl g => decide (g • y = y')
    | true, Sum.inr x' => decide (R x' y')
    | _, _ => false

/-- Extractor recovering the private witness `g⁻¹ • x'` from the isomorphism `g` (challenge
`false`) and the ciphered solution `x'` (challenge `true`), formalizing `main.tex:86`. -/
def isomorphismExtract (x₀ : X) (_ : Y) (_ : Y)
    (c : Bool) (z : G ⊕ X) (c' : Bool) (z' : G ⊕ X) : X :=
  match c, z, c', z' with
  | false, Sum.inl g, true, Sum.inr x' => g⁻¹ • x'
  | true, Sum.inr x', false, Sum.inl g => g⁻¹ • x'
  | _, _, _, _ => x₀

/-- Acceptance predicate of `isomorphismProtocol` on challenge `false` (reveal isomorphism). -/
@[simp] theorem isomorphismProtocol_accepts_false (R : X → Y → Prop) [DecidableRel R]
    (y y' : Y) (g : G) :
    (isomorphismProtocol (G := G) R).Accepts y y' false (Sum.inl g) ↔ g • y = y' := by
  simp [InteractiveProtocol.Accepts, isomorphismProtocol]

/-- Acceptance predicate of `isomorphismProtocol` on challenge `true` (reveal ciphered
solution). -/
@[simp] theorem isomorphismProtocol_accepts_true (R : X → Y → Prop) [DecidableRel R]
    (y y' : Y) (x' : X) :
    (isomorphismProtocol (G := G) R).Accepts y y' true (Sum.inr x') ↔ R x' y' := by
  simp [InteractiveProtocol.Accepts, isomorphismProtocol]

/-- Completeness of the interactive isomorphism protocol (`main.tex:78-90`): whenever the group
action preserves `R`, an honest prover holding a witness `R x y` is always accepted. -/
theorem isomorphismProtocol_complete (R : X → Y → Prop) [DecidableRel R]
    (hInv : ∀ (g : G) (x : X) (y : Y), R (g • x) (g • y) ↔ R x y) :
    (isomorphismProtocol (G := G) R).Complete R := by
  intro x y hxy g c
  cases c with
  | false => simp [InteractiveProtocol.Accepts, isomorphismProtocol]
  | true => simp [InteractiveProtocol.Accepts, isomorphismProtocol, (hInv g x y).mpr hxy]

/-- Special soundness of the interactive isomorphism protocol (`main.tex:86`): answering both
challenges for the same ciphered problem `y'` yields the original witness `g⁻¹ • x'`. -/
theorem isomorphismProtocol_specialSoundness (R : X → Y → Prop) [DecidableRel R]
    (hInv : ∀ (g : G) (x : X) (y : Y), R (g • x) (g • y) ↔ R x y) (x₀ : X) :
    (isomorphismProtocol (G := G) R).SpecialSoundness R (isomorphismExtract x₀) := by
  intro y y' c z c' z' hne hz hz'
  cases c <;> cases c'
  · exact absurd rfl hne
  · rcases z with g | x₁
    · rcases z' with g' | x'
      · simp [InteractiveProtocol.Accepts, isomorphismProtocol] at hz'
      · simp only [InteractiveProtocol.Accepts, isomorphismProtocol, decide_eq_true_eq] at hz hz'
        have hEq : g • (g⁻¹ • x') = x' := smul_inv_smul g x'
        rw [isomorphismExtract]
        exact (hInv g (g⁻¹ • x') y).mp (by rwa [hEq, hz])
    · simp [InteractiveProtocol.Accepts, isomorphismProtocol] at hz
  · rcases z with g | x'
    · simp [InteractiveProtocol.Accepts, isomorphismProtocol] at hz
    · rcases z' with g' | x₂
      · simp only [InteractiveProtocol.Accepts, isomorphismProtocol, decide_eq_true_eq] at hz hz'
        have hEq : g' • (g'⁻¹ • x') = x' := smul_inv_smul g' x'
        rw [isomorphismExtract]
        exact (hInv g' (g'⁻¹ • x') y).mp (by rwa [hEq, hz'])
      · simp [InteractiveProtocol.Accepts, isomorphismProtocol] at hz'
  · exact absurd rfl hne

/-- Witness-independence on challenge `false` (`main.tex:84`): revealing the ciphering isomorphism
produces an identical transcript `(g • y, Sum.inl g)` regardless of the prover's witness `x`. -/
theorem isomorphismProtocol_revealIso_independent_of_witness (R : X → Y → Prop) [DecidableRel R]
    (x₁ x₂ : X) (y : Y) (g : G) :
    ((isomorphismProtocol (G := G) R).commit x₁ y g,
      (isomorphismProtocol (G := G) R).respond x₁ y g false) =
    ((isomorphismProtocol (G := G) R).commit x₂ y g,
      (isomorphismProtocol (G := G) R).respond x₂ y g false) := by
  rfl

end IsomorphismProtocol

/-! ### Soundness Error Under Single and Repeated Rounds (`main.tex:89`) -/

section SoundnessBounds

variable {W Y T Z Rnd : Type*}

/-- For any special-sound protocol with binary challenge `Bool`, a cheating prover on an
unsatisfiable statement `y` can answer at most one of the two challenges. -/
theorem card_accepting_challenges_le_one {P : InteractiveProtocol W Y T Bool Z Rnd}
    {R : W → Y → Prop} {extract : Y → T → Bool → Z → Bool → Z → W}
    (hsound : P.SpecialSoundness R extract) {y : Y} (hno : ¬ ∃ w, R w y)
    (t : T) (respond : Bool → Z) :
    (Finset.univ.filter fun c : Bool ↦ P.Accepts y t c (respond c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
  by_contra hne
  exact hno ⟨extract y t c₁ (respond c₁) c₂ (respond c₂), hsound hne hc₁ hc₂⟩

/-- Single-round cheating probability bound (`main.tex:89`): a forged proof succeeds on at most a
`1 / 2` fraction of binary challenges. -/
theorem cheating_accept_prob_le_half {P : InteractiveProtocol W Y T Bool Z Rnd}
    {R : W → Y → Prop} {extract : Y → T → Bool → Z → Bool → Z → W}
    (hsound : P.SpecialSoundness R extract) {y : Y} (hno : ¬ ∃ w, R w y)
    (t : T) (respond : Bool → Z) :
    ((Finset.univ.filter fun c : Bool ↦ P.Accepts y t c (respond c)).card : ℚ) /
        Fintype.card Bool ≤ 1 / 2 := by
  have hcard := card_accepting_challenges_le_one hsound hno t respond
  have hle : (((Finset.univ.filter fun c : Bool ↦ P.Accepts y t c (respond c)).card : ℕ) : ℚ) ≤
      (1 : ℚ) := by
    exact_mod_cast hcard
  have hdiv : (((Finset.univ.filter fun c : Bool ↦ P.Accepts y t c (respond c)).card : ℚ)) / 2 ≤
      (1 : ℚ) / 2 :=
    div_le_div_of_nonneg_right hle (by norm_num)
  simpa [Fintype.card_bool] using hdiv

/-- For `k` parallel rounds (`InteractiveProtocol.parallelRepetition`), a cheating prover on an
unsatisfiable statement `y` can answer at most one of the `2^k` challenge vectors. -/
theorem parallelRepetition_card_accepting_le_one {P : InteractiveProtocol W Y T Bool Z Rnd}
    {R : W → Y → Prop} {extract : Y → T → Bool → Z → Bool → Z → W}
    (hsound : P.SpecialSoundness R extract) {y : Y} (hno : ¬ ∃ w, R w y)
    (k : ℕ) (t : Fin k → T) (respond : (Fin k → Bool) → Fin k → Z) :
    (Finset.univ.filter fun c : Fin k → Bool ↦
      (P.parallelRepetition k).Accepts y t c (respond c)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro c₁ hc₁ c₂ hc₂
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    InteractiveProtocol.parallelRepetition_accepts_iff] at hc₁ hc₂
  by_contra hne
  have hex : ∃ j : Fin k, c₁ j ≠ c₂ j := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨j, hj⟩ := hex
  exact hno ⟨extract y (t j) (c₁ j) (respond c₁ j) (c₂ j) (respond c₂ j),
    hsound hj (hc₁ j) (hc₂ j)⟩

/-- Exponential soundness decay over `k` independent rounds (`main.tex:89`): repeating a
special-sound binary-challenge protocol `k` times reduces any cheating prover's acceptance
probability to at most `(1 / 2) ^ k`. -/
theorem parallelRepetition_cheating_accept_prob_le {P : InteractiveProtocol W Y T Bool Z Rnd}
    {R : W → Y → Prop} {extract : Y → T → Bool → Z → Bool → Z → W}
    (hsound : P.SpecialSoundness R extract) {y : Y} (hno : ¬ ∃ w, R w y)
    (k : ℕ) (t : Fin k → T) (respond : (Fin k → Bool) → Fin k → Z) :
    ((Finset.univ.filter fun c : Fin k → Bool ↦
        (P.parallelRepetition k).Accepts y t c (respond c)).card : ℚ) /
        Fintype.card (Fin k → Bool) ≤ (1 / 2 : ℚ) ^ k := by
  have hcard := parallelRepetition_card_accepting_le_one hsound hno k t respond
  have hle : (((Finset.univ.filter fun c : Fin k → Bool ↦
      (P.parallelRepetition k).Accepts y t c (respond c)).card : ℕ) : ℚ) ≤ (1 : ℚ) := by
    exact_mod_cast hcard
  have hden : (Fintype.card (Fin k → Bool) : ℚ) = (2 : ℚ) ^ k := by
    simp
  rw [hden, one_div, inv_pow, ← one_div]
  exact div_le_div_of_nonneg_right hle (by positivity)

end SoundnessBounds

/-! ### Table 1 Instantiation 1: `HamiltonianCycle` (`main.tex:101`) -/

section HamiltonianCycleProtocol

/-- A vertex permutation `π : Equiv.Perm (Fin n)` is a Hamiltonian cycle ordering of `G` when
every consecutive pair `(π i, π (finRotate n i))` is adjacent in `G`. -/
def IsHamiltonianOrdering {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i : Fin n, G.Adj (π i) (π (finRotate n i))

/-- Pushforward of a `SimpleGraph (Fin n)` along a vertex permutation `σ : Equiv.Perm (Fin n)`. -/
def permActGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    SimpleGraph (Fin n) :=
  Equiv.simpleGraph σ G

/-- Adjacency characterization of `permActGraph`. -/
@[simp] theorem permActGraph_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n))
    (u v : Fin n) : (permActGraph σ G).Adj u v ↔ G.Adj (σ⁻¹ u) (σ⁻¹ v) := by
  simp [permActGraph, Equiv.simpleGraph]

/-- Left action of vertex permutations `Equiv.Perm (Fin n)` on `SimpleGraph (Fin n)`. -/
local instance instMulActionPermSimpleGraph (n : ℕ) :
    MulAction (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) where
  smul := permActGraph
  one_smul G := by
    change permActGraph 1 G = G
    ext u v
    simp
  mul_smul σ τ G := by
    change permActGraph (σ * τ) G = permActGraph σ (permActGraph τ G)
    ext u v
    simp [mul_inv_rev]

/-- Graph isomorphisms preserve Hamiltonian cycle orderings (`main.tex:101`). -/
theorem isHamiltonianOrdering_smul_iff {n : ℕ} (σ π : Equiv.Perm (Fin n))
    (G : SimpleGraph (Fin n)) :
    IsHamiltonianOrdering (σ * π) (permActGraph σ G) ↔ IsHamiltonianOrdering π G := by
  simp [IsHamiltonianOrdering, permActGraph_adj]

/-- Every Hamiltonian cycle ordering on `n ≥ 3` vertices certifies Mathlib's
`SimpleGraph.IsHamiltonian`. -/
theorem isHamiltonian_of_isHamiltonianOrdering {n : ℕ} (hn : 3 ≤ n)
    {π : Equiv.Perm (Fin n)} {G : SimpleGraph (Fin n)} (hπ : IsHamiltonianOrdering π G) :
    G.IsHamiltonian := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hle : (SimpleGraph.cycleGraph (m + 3)).map π.toEmbedding ≤ G := by
    intro u v huv
    rw [SimpleGraph.map_adj] at huv
    obtain ⟨a, b, hab, rfl, rfl⟩ := huv
    change (SimpleGraph.cycleGraph ((m + 1) + 2)).Adj a b at hab
    rw [SimpleGraph.cycleGraph_adj] at hab
    have hrot (x : Fin (m + 3)) : finRotate (m + 3) x = x + 1 := by
      ext
      rw [coe_finRotate, Fin.val_add, Fin.val_one']
      split_ifs with hlast
      · subst hlast
        simp [Fin.last]
      · have hlt : x.1 + 1 < m + 3 := by
          have hx : x.1 ≠ m + 2 := fun h ↦ hlast (Fin.ext h)
          omega
        exact (Nat.mod_eq_of_lt hlt).symm
    rcases hab with hsub | hsub
    · have ha : a = finRotate (m + 3) b := by
        rw [hrot b, ← hsub, add_comm b (a - b), sub_add_cancel]
      subst ha
      exact (hπ b).symm
    · have hb : b = finRotate (m + 3) a := by
        rw [hrot a, ← hsub, add_comm a (b - a), sub_add_cancel]
      subst hb
      exact hπ a
  have hcyc : (SimpleGraph.cycleGraph (m + 3)).IsHamiltonian :=
    (SimpleGraph.Walk.IsHamiltonianCycle.cycleGraph_cycle m).isHamiltonian
  have hmap : ((SimpleGraph.cycleGraph (m + 3)).map π.toEmbedding).IsHamiltonian := by
    intro hcard
    obtain ⟨v, p, hp⟩ := hcyc hcard
    exact ⟨π v, p.map (SimpleGraph.Iso.map π (SimpleGraph.cycleGraph (m + 3))).toHom,
      hp.map π.bijective⟩
  exact hmap.mono hle

/-- The interactive `HamiltonianCycle` protocol (`main.tex:101`, Table 1). -/
noncomputable def hamiltonianProtocol (n : ℕ) :
    InteractiveProtocol (Equiv.Perm (Fin n)) (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) Bool
      (Equiv.Perm (Fin n) ⊕ Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) := by
  classical
  exact isomorphismProtocol (G := Equiv.Perm (Fin n)) (IsHamiltonianOrdering (n := n))

/-- Completeness of `hamiltonianProtocol`. -/
theorem hamiltonianProtocol_complete (n : ℕ) :
    (hamiltonianProtocol n).Complete (IsHamiltonianOrdering (n := n)) := by
  classical
  simpa [hamiltonianProtocol] using
    isomorphismProtocol_complete (G := Equiv.Perm (Fin n)) (IsHamiltonianOrdering (n := n))
      (fun σ π G ↦ isHamiltonianOrdering_smul_iff σ π G)

/-- Special soundness of `hamiltonianProtocol`. -/
theorem hamiltonianProtocol_specialSoundness (n : ℕ) :
    (hamiltonianProtocol n).SpecialSoundness (IsHamiltonianOrdering (n := n))
      (isomorphismExtract (1 : Equiv.Perm (Fin n))) := by
  classical
  simpa [hamiltonianProtocol] using
    isomorphismProtocol_specialSoundness (G := Equiv.Perm (Fin n))
      (IsHamiltonianOrdering (n := n))
      (fun σ π G ↦ isHamiltonianOrdering_smul_iff σ π G) 1

/-- Non-degenerate witness: the 4-cycle graph `cycleGraph 4` has a Hamiltonian ordering `1`,
and `⊥` on `Fin 4` has no Hamiltonian ordering. -/
theorem hamiltonianProtocol_witness :
    IsHamiltonianOrdering (1 : Equiv.Perm (Fin 4)) (SimpleGraph.cycleGraph 4) ∧
      ¬ ∃ π : Equiv.Perm (Fin 4), IsHamiltonianOrdering π (⊥ : SimpleGraph (Fin 4)) := by
  constructor
  · intro i
    fin_cases i <;> decide
  · rintro ⟨π, hπ⟩
    exact hπ 0

end HamiltonianCycleProtocol

/-! ### Table 1 Instantiation 2: `3-SAT` (`main.tex:103`) -/

section ThreeSATProtocol

open Cslib.Logic.PL

/-- Signed permutations of `n` Boolean variables (the hyperoctahedral group `(ℤ/2ℤ)^n ⋊ S_n`),
acting on literals by permuting variables and flipping their polarity (`main.tex:103`). -/
@[ext] structure SignedPerm (n : ℕ) where
  /-- Permutation of variable indices. -/
  perm : Equiv.Perm (Fin n)
  /-- Per-variable sign flip bit (`true` negates the literal). -/
  flip : Fin n → Bool
  deriving DecidableEq

/-- Equivalence between `SignedPerm n` and `Equiv.Perm (Fin n) × (Fin n → Bool)`. -/
def SignedPerm.equivProd (n : ℕ) : SignedPerm n ≃ Equiv.Perm (Fin n) × (Fin n → Bool) where
  toFun g := (g.perm, g.flip)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `SignedPerm n` is finite for every `n`. -/
instance instFintypeSignedPerm (n : ℕ) : Fintype (SignedPerm n) :=
  Fintype.ofEquiv _ (SignedPerm.equivProd n).symm

/-- Group structure on `SignedPerm n` (wreath product of `Bool` under `xor` by `S_n`). -/
instance instGroupSignedPerm (n : ℕ) : Group (SignedPerm n) where
  one := ⟨1, fun _ ↦ false⟩
  mul g₂ g₁ := ⟨g₂.perm * g₁.perm, fun v ↦ xor (g₁.flip v) (g₂.flip (g₁.perm v))⟩
  inv g := ⟨g.perm⁻¹, fun v ↦ g.flip (g.perm⁻¹ v)⟩
  mul_assoc g₃ g₂ g₁ := by
    refine SignedPerm.ext ?_ ?_
    · exact mul_assoc g₃.perm g₂.perm g₁.perm
    · funext v
      exact (Bool.xor_assoc _ _ _).symm
  one_mul g := by
    refine SignedPerm.ext ?_ ?_
    · exact one_mul g.perm
    · funext v
      exact Bool.xor_false (g.flip v)
  mul_one g := by
    refine SignedPerm.ext ?_ ?_
    · exact mul_one g.perm
    · funext v
      exact Bool.false_xor (g.flip v)
  inv_mul_cancel g := by
    refine SignedPerm.ext ?_ ?_
    · exact inv_mul_cancel g.perm
    · funext v
      change xor (g.flip v) (g.flip (g.perm⁻¹ (g.perm v))) = false
      simp [Equiv.Perm.inv_def]

/-- A 3-SAT formula with `m` 3-literal blocks over `n` Boolean variables (`main.tex:103`). -/
abbrev ThreeSATBlock (n m : ℕ) : Type := Fin m → Fin 3 → Literal (Fin n)

/-- Convert a `ThreeSATBlock n m` to a canonical `Cslib.Logic.PL.CNF (Fin n)`. -/
def ThreeSATBlock.toCNF {n m : ℕ} (φ : ThreeSATBlock n m) : CNF (Fin n) :=
  List.ofFn fun i : Fin m ↦ List.ofFn (φ i)

/-- Every clause of `φ.toCNF` has length `3`. -/
theorem ThreeSATBlock.clause_length_eq_three {n m : ℕ} (φ : ThreeSATBlock n m)
    {c : Clause (Fin n)} (hc : c ∈ φ.toCNF) : c.length = 3 := by
  simp only [ThreeSATBlock.toCNF, List.mem_ofFn] at hc
  obtain ⟨i, rfl⟩ := hc
  simp

/-- A Boolean assignment `α : Fin n → Bool` satisfies `φ : ThreeSATBlock n m` iff it satisfies
the canonical `Cslib.Logic.PL.CNF` formula `φ.toCNF`. -/
def ThreeSATBlock.Satisfies {n m : ℕ} (α : Fin n → Bool) (φ : ThreeSATBlock n m) : Prop :=
  φ.toCNF.eval α = true

/-- Decidability of `ThreeSATBlock.Satisfies`. -/
instance instDecidableThreeSATBlockSatisfies {n m : ℕ} (α : Fin n → Bool)
    (φ : ThreeSATBlock n m) : Decidable (ThreeSATBlock.Satisfies α φ) :=
  inferInstanceAs (Decidable (φ.toCNF.eval α = true))

/-- Explicit clause-wise characterization of `ThreeSATBlock.Satisfies`. -/
theorem ThreeSATBlock.satisfies_iff {n m : ℕ} (α : Fin n → Bool) (φ : ThreeSATBlock n m) :
    ThreeSATBlock.Satisfies α φ ↔
      ∀ i : Fin m, ∃ j : Fin 3, α (φ i j).1 = (φ i j).2 := by
  simp only [ThreeSATBlock.Satisfies, ThreeSATBlock.toCNF, CNF.eval_eq_true_iff, List.mem_ofFn,
    forall_exists_index, forall_apply_eq_imp_iff, Clause.eval_eq_true_iff]
  constructor
  · intro h i
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := h i
    exact ⟨j, hj⟩
  · intro h i
    obtain ⟨j, hj⟩ := h i
    exact ⟨φ i j, ⟨j, rfl⟩, hj⟩

/-- Ciphering group for `m`-clause 3-SAT formulas over `n` variables: a permutation of the
clauses (`Equiv.Perm (Fin m)`) together with a signed permutation of the variables (`SignedPerm n`),
matching `main.tex:103`. -/
abbrev ThreeSATCipher (n m : ℕ) : Type := Equiv.Perm (Fin m) × SignedPerm n

/-- Action of `ThreeSATCipher n m` on Boolean assignments `Fin n → Bool`. -/
def actAssignment {n m : ℕ} (g : ThreeSATCipher n m) (α : Fin n → Bool) : Fin n → Bool :=
  fun w ↦ xor (α (g.2.perm⁻¹ w)) (g.2.flip (g.2.perm⁻¹ w))

/-- Action of `ThreeSATCipher n m` on 3-SAT block formulas: permutes clauses, permutes variables,
and flips literal signs. -/
def actThreeSAT {n m : ℕ} (g : ThreeSATCipher n m) (φ : ThreeSATBlock n m) :
    ThreeSATBlock n m :=
  fun i j ↦
    let lit := φ (g.1⁻¹ i) j
    (g.2.perm lit.1, xor lit.2 (g.2.flip lit.1))

/-- Left group action of `ThreeSATCipher n m` on Boolean assignments. -/
local instance instMulActionThreeSATAssignment (n m : ℕ) :
    MulAction (ThreeSATCipher n m) (Fin n → Bool) where
  smul := actAssignment
  one_smul α := by
    funext w
    change actAssignment (1, ⟨1, fun _ ↦ false⟩) α w = α w
    simp [actAssignment]
  mul_smul g₂ g₁ α := by
    funext w
    change xor (α ((g₂.2.perm * g₁.2.perm)⁻¹ w))
        (xor (g₁.2.flip ((g₂.2.perm * g₁.2.perm)⁻¹ w))
          (g₂.2.flip (g₁.2.perm ((g₂.2.perm * g₁.2.perm)⁻¹ w)))) =
      xor (xor (α (g₁.2.perm⁻¹ (g₂.2.perm⁻¹ w))) (g₁.2.flip (g₁.2.perm⁻¹ (g₂.2.perm⁻¹ w))))
        (g₂.2.flip (g₂.2.perm⁻¹ w))
    simp [mul_inv_rev, Equiv.Perm.inv_def]

/-- Left group action of `ThreeSATCipher n m` on `ThreeSATBlock n m`. -/
local instance instMulActionThreeSATBlock (n m : ℕ) :
    MulAction (ThreeSATCipher n m) (ThreeSATBlock n m) where
  smul := actThreeSAT
  one_smul φ := by
    funext i j
    change actThreeSAT (1, ⟨1, fun _ ↦ false⟩) φ i j = φ i j
    simp [actThreeSAT]
  mul_smul g₂ g₁ φ := by
    funext i j
    change ((g₂.2.perm * g₁.2.perm) (φ ((g₂.1 * g₁.1)⁻¹ i) j).1,
        xor (φ ((g₂.1 * g₁.1)⁻¹ i) j).2
          (xor (g₁.2.flip (φ ((g₂.1 * g₁.1)⁻¹ i) j).1)
            (g₂.2.flip (g₁.2.perm (φ ((g₂.1 * g₁.1)⁻¹ i) j).1)))) =
      (g₂.2.perm (g₁.2.perm (φ (g₁.1⁻¹ (g₂.1⁻¹ i)) j).1),
        xor (xor (φ (g₁.1⁻¹ (g₂.1⁻¹ i)) j).2 (g₁.2.flip (φ (g₁.1⁻¹ (g₂.1⁻¹ i)) j).1))
          (g₂.2.flip (g₁.2.perm (φ (g₁.1⁻¹ (g₂.1⁻¹ i)) j).1)))
    simp [mul_inv_rev, Equiv.Perm.inv_def]

/-- Ciphering a 3-SAT formula and assignment by a clause permutation and signed variable
permutation preserves satisfaction (`main.tex:103`). -/
theorem threeSAT_satisfies_smul_iff {n m : ℕ} (g : ThreeSATCipher n m)
    (α : Fin n → Bool) (φ : ThreeSATBlock n m) :
    ThreeSATBlock.Satisfies (actAssignment g α) (actThreeSAT g φ) ↔
      ThreeSATBlock.Satisfies α φ := by
  simp only [ThreeSATBlock.satisfies_iff, actAssignment, actThreeSAT]
  constructor
  · intro h i
    obtain ⟨j, hj⟩ := h (g.1 i)
    refine ⟨j, ?_⟩
    simpa [Equiv.Perm.inv_def] using hj
  · intro h i
    obtain ⟨j, hj⟩ := h (g.1⁻¹ i)
    refine ⟨j, ?_⟩
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hj ⊢
    rw [hj]

/-- The interactive `3-SAT` protocol (`main.tex:103`, Table 1). -/
def threeSATProtocol (n m : ℕ) :
    InteractiveProtocol (Fin n → Bool) (ThreeSATBlock n m) (ThreeSATBlock n m) Bool
      (ThreeSATCipher n m ⊕ (Fin n → Bool)) (ThreeSATCipher n m) :=
  isomorphismProtocol (G := ThreeSATCipher n m) (ThreeSATBlock.Satisfies (n := n) (m := m))

/-- Completeness of `threeSATProtocol`. -/
theorem threeSATProtocol_complete (n m : ℕ) :
    (threeSATProtocol n m).Complete (ThreeSATBlock.Satisfies (n := n) (m := m)) :=
  isomorphismProtocol_complete (G := ThreeSATCipher n m)
    (ThreeSATBlock.Satisfies (n := n) (m := m))
    (fun g α φ ↦ threeSAT_satisfies_smul_iff g α φ)

/-- Special soundness of `threeSATProtocol`. -/
theorem threeSATProtocol_specialSoundness (n m : ℕ) :
    (threeSATProtocol n m).SpecialSoundness (ThreeSATBlock.Satisfies (n := n) (m := m))
      (isomorphismExtract (fun _ ↦ false)) :=
  isomorphismProtocol_specialSoundness (G := ThreeSATCipher n m)
    (ThreeSATBlock.Satisfies (n := n) (m := m))
    (fun g α φ ↦ threeSAT_satisfies_smul_iff g α φ) (fun _ ↦ false)

/-- Non-degenerate witness: a nontrivial 2-clause 3-SAT instance on 3 variables with a satisfying
assignment `(true, false, true)`, paired with an unsatisfiable 2-clause 3-SAT instance. -/
theorem threeSATProtocol_witness :
    ThreeSATBlock.Satisfies (![true, false, true] : Fin 3 → Bool)
        (![![(0, true), (1, true), (2, false)], ![(0, false), (1, false), (2, true)]] :
          ThreeSATBlock 3 2) ∧
      ¬ ∃ β : Fin 1 → Bool,
        ThreeSATBlock.Satisfies β
          (![![(0, true), (0, true), (0, true)], ![(0, false), (0, false), (0, false)]] :
            ThreeSATBlock 1 2) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨β, hβ⟩
  rw [ThreeSATBlock.satisfies_iff] at hβ
  obtain ⟨j₀, hj₀⟩ := hβ 0
  obtain ⟨j₁, hj₁⟩ := hβ 1
  have h0 : β 0 = true := by fin_cases j₀ <;> simpa using hj₀
  have h1 : β 0 = false := by fin_cases j₁ <;> simpa using hj₁
  rw [h0] at h1
  cases h1

end ThreeSATProtocol

/-! ### Section 1.2: Cook–Levin Theorem and Boolean Circuit Compilation (`main.tex:112-115`) -/

section ArbitraryComputations

/-- Recall of the Cook–Levin theorem (`main.tex:113`): propositional satisfiability `SAT` is
NP-complete. -/
theorem cook_levin_sat_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encCNF Cslib.Complexity.SAT :=
  Cslib.Complexity.CookLevin.SAT_npComplete

/-- Recall of 3-SAT NP-completeness (`main.tex:103,113`): `ThreeSAT` is NP-complete. -/
theorem threeSAT_npComplete :
    Cslib.Complexity.NPComplete Cslib.Complexity.encCNF Cslib.Complexity.ThreeSAT :=
  Cslib.Complexity.ThreeSAT_npComplete

/-- Recall of Tseitin's Boolean circuit compilation to 3-SAT (`main.tex:114`): any Boolean
circuit over `AND`, `OR`, `NOT`, and constants compiles into an equisatisfiable 3-CNF formula
whose every clause has length `3`. -/
theorem boolean_circuit_to_threeSAT {n : ℕ}
    (c : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.signature n 1) :
    ((Cslib.Circuits.Boolean.tseitinSatCNF [] n c.code.1 (c.outputs 0).toNat).Satisfiable ↔
        ∃ y : Cslib.BitString n, c.eval Cslib.Circuits.Boolean.interpretation y 0 = true) ∧
      ∀ cl ∈ Cslib.Circuits.Boolean.tseitinSatCNF [] n c.code.1 (c.outputs 0).toNat,
        cl.length = 3 := by
  refine ⟨?_, fun cl hcl ↦ Cslib.Circuits.Boolean.length_of_mem_tseitinSatCNF hcl⟩
  simpa using
    Cslib.Circuits.Boolean.satisfiable_tseitinSatCNF_circuit_iff c (x := []) (Nat.zero_le n)

end ArbitraryComputations

end Papers.arxiv_2401_02935
