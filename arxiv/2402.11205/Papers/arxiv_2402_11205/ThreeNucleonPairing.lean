module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.OCGateBlocks

/-!
# Three-Nucleon Pairing Model and Direct Block-Encoding Circuit (`arXiv:2402.11205v3`)

This module formalizes Section 5.2 (`examples.tex:167-386`) of D. Liu, W. Du, L. Lin,
J. P. Vary, and C. Yang, *"An Efficient Quantum Circuit for Block Encoding a Pairing
Hamiltonian"* (`arXiv:2402.11205v3`), proved under standard Lean axioms.

## Main declarations

- `SingleParticleQN`, `threeNucleonSPBasis`, `nucleonCount`, `twoMJ`: restricted six-spin-orbital
  single-particle basis and conserved nucleon number and doubled angular momentum projection.
- `threeNucleonHamiltonian`, `threeNucleonHamiltonian_eq_sum_pair`,
  `threeNucleonHamiltonian_isHermitian`, `threeNucleonHamiltonian_conserves_qn`: six-qubit
  fermionic pairing Hamiltonian, quasiparticle equivalence, Hermiticity, and symmetry laws.
- `mjPlusHalfStates`, `mjPlusHalfBlockMatrix`, `eq28TargetMatrix`,
  `mjPlusHalfBlockMatrix_eq_eq28TargetMatrix`: $M_J$ sector decomposition ($1 + 9 + 9 + 1 = 20$)
  of the three-nucleon space and analytical evaluation of the $9 \times 9$ $M_J = +1/2$ block.
- `threeNucleonCircuit5`, `threeNucleonCircuit6`,
  `threeNucleonCircuit5_isExactQubitBlockEncoding`,
  `threeNucleonCircuit6_isExactQubitBlockEncoding`: five-ancilla `(16, 5)` and six-ancilla
  `(16, 6)` gate-level unitary block-encoding circuits, step-by-step evolution on $|110100\rangle$,
  and exact block-encoding across the 64-dimensional Fock space and $M_J = +1/2$ sector.

## Source correspondence

- `Table 1` (`examples.tex:185-204`):
  `SingleParticleQN`, `threeNucleonSPBasis`, `nucleonCount`, `twoMJ`.
- `Eq. (26)` (`examples.tex:175-182, 247-250`):
  `threeNucleonHamiltonian`, `threeNucleonHamiltonian_eq_sum_pair`.
- `Figure 14` (`examples.tex:255-292`):
  `pairUBlockDiag`, `pairOffGate1`, `pairOffGate2`, `pairUBlock6`, `threeNucleonOC6`.
- `Table 2` (`examples.tex:297-330`) & `Eq. (28)` (`examples.tex:302-315`):
  `threeNucleon_card_eq_twenty`, `mjPlusHalfStates`, `mjPlusHalfBlockMatrix_eq_eq28TargetMatrix`.
- `Eq. (29)` (`examples.tex:336-352`):
  `threeNucleonOC5_step_init`, `threeNucleonOC5_step_u00`, `threeNucleonOC5_step_u01`,
  `threeNucleonOC5_step_final`, `threeNucleonCircuit5_entry_mjPlusHalfZero_iff`,
  `threeNucleonCircuit5_isExactQubitBlockEncoding`,
  `threeNucleonCircuit6_isExactQubitBlockEncoding`.

## Formalization notes

- As in `Figure 6` (`circuit.tex`), the final open-control CNOT in the right panel of `Figure 14`
  (`examples.tex:274-288`) carries the selection-register control $C_{l_1, l_2}$ (`uOffGate4`) so
  subsequent $U_{l_1', l_2'}$ blocks preserve `a = false`. In the pre-diffusion display of
  `Eq. (29)` (`examples.tex:345`), the off-diagonal term mapping $|110100\rangle$ to
  $|000111\rangle$ is $c_4^\dagger c_5^\dagger c_1 c_0$ at $(l_1, l_2) = (2, 0)$, yielding the
  exact stated post-diffusion amplitude $1/16$ on $|110100\rangle$ and $|000111\rangle$ and $0$
  on all other 62 states.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Restricted six-spin-orbital basis and conserved quantum numbers -/

/-- Single-particle quantum numbers `(radialN, orbitalL, twoJ, twoMj)` of a nucleon spin-orbital
in the restricted pairing basis. -/
structure SingleParticleQN where
  /-- Principal radial quantum number $n$. -/
  radialN : ℕ
  /-- Orbital angular momentum quantum number $l$. -/
  orbitalL : ℕ
  /-- Doubled total angular momentum $2j$. -/
  twoJ : ℕ
  /-- Doubled total angular momentum projection $2m_j$. -/
  twoMj : ℤ
  deriving DecidableEq, Repr

/-- Restricted six-spin-orbital single-particle basis with $n = \lfloor i / 2 \rfloor \in
\{0, 1, 2\}$, $l = 0$, $2j = 1$, and $2m_j = -1$ on even indices and $+1$ on odd indices. -/
def threeNucleonSPBasis (i : Fin 6) : SingleParticleQN :=
  ⟨i.1 / 2, 0, 1, if i.1 % 2 = 0 then -1 else 1⟩

lemma threeNucleonSPBasis_def (i : Fin 6) :
    threeNucleonSPBasis i = ⟨i.1 / 2, 0, 1, if i.1 % 2 = 0 then -1 else 1⟩ := by rfl

@[simp]
lemma threeNucleonSPBasis_twoMj (i : Fin 6) :
    (threeNucleonSPBasis i).twoMj = if i.1 % 2 = 0 then -1 else 1 := by rfl

/-- Total nucleon number $\sum_{i=0}^5 j_i$ of a six-spin-orbital Fock occupation bitstring `j`. -/
def nucleonCount (j : Fin 6 → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin 6 ↦ j i).card

lemma nucleonCount_def (j : Fin 6 → Bool) :
    nucleonCount j = (Finset.univ.filter fun i : Fin 6 ↦ j i).card := by rfl

/-- Doubled total angular momentum projection $2M_J = \sum_{i : j_i = 1} 2m_{j, i}$ of a
six-spin-orbital Fock occupation bitstring `j`. -/
def twoMJ (j : Fin 6 → Bool) : ℤ :=
  ∑ i : Fin 6, if j i then (threeNucleonSPBasis i).twoMj else 0

lemma twoMJ_def (j : Fin 6 → Bool) :
    twoMJ j = ∑ i : Fin 6, if j i then (threeNucleonSPBasis i).twoMj else 0 := by rfl

/-! ### 2. Six-qubit fermionic pairing Hamiltonian and symmetry conservation -/

/-- Six-qubit fermionic pairing Hamiltonian
$\mathcal{H}_{\mathrm{pair}} = \sum_{l_1, l_2 = 0}^2 c_{2l_1}^\dagger c_{2l_1+1}^\dagger
c_{2l_2+1} c_{2l_2}$ on the 64-dimensional six-spin-orbital Fock space. -/
noncomputable def threeNucleonHamiltonian : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ :=
  ∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
    fermionCreate 6 (pairModeEven l₁) * fermionCreate 6 (pairModeOdd l₁) *
      fermionAnnihilate 6 (pairModeOdd l₂) * fermionAnnihilate 6 (pairModeEven l₂)

lemma threeNucleonHamiltonian_def :
    threeNucleonHamiltonian =
      ∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
        fermionCreate 6 (pairModeEven l₁) * fermionCreate 6 (pairModeOdd l₁) *
          fermionAnnihilate 6 (pairModeOdd l₂) * fermionAnnihilate 6 (pairModeEven l₂) := by rfl

/-- The explicit four-fermion sum defining `threeNucleonHamiltonian` equals the paired
quasiparticle operator sum $\sum_{l_1, l_2 = 0}^2 a_{l_1}^\dagger a_{l_2}$. -/
theorem threeNucleonHamiltonian_eq_sum_pair :
    threeNucleonHamiltonian =
      ∑ l₁ : Fin 3, ∑ l₂ : Fin 3, pairCreate 3 l₁ * pairAnnihilate 3 l₂ := by
  rw [threeNucleonHamiltonian_def]
  refine Finset.sum_congr rfl fun l₁ _ ↦ Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [pairCreate_def, pairAnnihilate_def, mul_assoc]

/-- `threeNucleonHamiltonian` is Hermitian on the 64-dimensional six-spin-orbital Fock space. -/
theorem threeNucleonHamiltonian_isHermitian : threeNucleonHamiltonian.IsHermitian := by
  rw [Matrix.IsHermitian, threeNucleonHamiltonian_eq_sum_pair, Matrix.conjTranspose_sum]
  have hinner : ∀ l₁ : Fin 3,
      (∑ l₂ : Fin 3, pairCreate 3 l₁ * pairAnnihilate 3 l₂)ᴴ =
        ∑ l₂ : Fin 3, pairCreate 3 l₂ * pairAnnihilate 3 l₁ := fun l₁ ↦ by
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
    rw [Matrix.conjTranspose_mul, pairAnnihilate_conjTranspose, pairCreate_conjTranspose]
  simp_rw [hinner]
  exact Finset.sum_comm

/-- Even single-particle orbital index $2p \in \mathrm{Fin}\ 6$ of pair $p \in \mathrm{Fin}\ 3$. -/
def evenOrb (p : Fin 3) : Fin 6 := ⟨2 * p.1, by omega⟩

/-- Odd single-particle orbital index $2p + 1 \in \mathrm{Fin}\ 6$ of pair
$p \in \mathrm{Fin}\ 3$. -/
def oddOrb (p : Fin 3) : Fin 6 := ⟨2 * p.1 + 1, by omega⟩

private lemma pairModeEven_eq_evenOrb (p : Fin 3) : pairModeEven p = evenOrb p :=
  Fin.ext (pairModeEven_val p)

private lemma pairModeOdd_eq_oddOrb (p : Fin 3) : pairModeOdd p = oddOrb p :=
  Fin.ext (pairModeOdd_val p)

/-- Fermionic pair-hopping validity condition on a six-spin-orbital Fock ket `j` for
$c_{2p}^\dagger c_{2p+1}^\dagger c_{2q+1} c_{2q}$: pair `q` is doubly occupied and, when `p ≠ q`,
pair `p` is doubly vacant. -/
@[expose]
def fermionPairCond (p q : Fin 3) (j : Fin 6 → Bool) : Prop :=
  (j (evenOrb q) = true ∧ j (oddOrb q) = true) ∧
    (p = q ∨ (j (evenOrb p) = false ∧ j (oddOrb p) = false))

lemma fermionPairCond_iff (p q : Fin 3) (j : Fin 6 → Bool) :
    fermionPairCond p q j ↔
      (j (evenOrb q) = true ∧ j (oddOrb q) = true) ∧
        (p = q ∨ (j (evenOrb p) = false ∧ j (oddOrb p) = false)) := by rfl

/-- Decidability of `fermionPairCond p q j`. -/
instance instDecidableFermionPairCond (p q : Fin 3) (j : Fin 6 → Bool) :
    Decidable (fermionPairCond p q j) :=
  inferInstanceAs (Decidable
    ((j (evenOrb q) = true ∧ j (oddOrb q) = true) ∧
      (p = q ∨ (j (evenOrb p) = false ∧ j (oddOrb p) = false))))

/-- Permutation of `Fin 6` exchanging `(2p, 2p+1) ↔ (2q, 2q+1)`. -/
def pairSwapPerm (p q : Fin 3) : Equiv.Perm (Fin 6) :=
  Equiv.swap (oddOrb p) (oddOrb q) * Equiv.swap (evenOrb p) (evenOrb q)

/-- Two-orbital pair-swapped Fock bitstring `j ∘ pairSwapPerm p q`. -/
def pairSwapState (p q : Fin 3) (j : Fin 6 → Bool) : Fin 6 → Bool :=
  j ∘ pairSwapPerm p q

@[simp]
lemma pairSwapState_apply (p q : Fin 3) (j : Fin 6 → Bool) (k : Fin 6) :
    pairSwapState p q j k = j (pairSwapPerm p q k) := by rfl

private lemma pairSwapPerm_props (p q : Fin 3) :
    pairSwapPerm p q (evenOrb p) = evenOrb q ∧
      pairSwapPerm p q (evenOrb q) = evenOrb p ∧
      pairSwapPerm p q (oddOrb p) = oddOrb q ∧
      pairSwapPerm p q (oddOrb q) = oddOrb p ∧
      pairSwapPerm p q = pairSwapPerm q p ∧
      pairSwapPerm p p = 1 := by
  revert p q; decide

private lemma pairSwapPerm_involutive (p q : Fin 3) (k : Fin 6) :
    pairSwapPerm p q (pairSwapPerm p q k) = k := by
  revert p q k; decide

private lemma pairSwapState_involutive (p q : Fin 3) (j : Fin 6 → Bool) :
    pairSwapState p q (pairSwapState p q j) = j := by
  ext k; exact congrArg j (pairSwapPerm_involutive p q k)

private lemma pairSwapState_self (p : Fin 3) (j : Fin 6 → Bool) :
    pairSwapState p p j = j := by
  ext k; simp [(pairSwapPerm_props p p).2.2.2.2.2]

private lemma fermionPairCond_pairSwapState (p q : Fin 3) (j : Fin 6 → Bool) :
    fermionPairCond q p (pairSwapState p q j) ↔ fermionPairCond p q j := by
  rcases pairSwapPerm_props p q with ⟨h1, h2, h3, h4, _, _⟩
  simp only [fermionPairCond_iff, pairSwapState_apply, h1, h2, h3, h4]
  exact and_congr Iff.rfl (or_congr eq_comm Iff.rfl)

/-- Computational-basis matrix element formula for `threeNucleonHamiltonian`:
$\mathcal{H}_{\mathrm{pair}}(i, j)$ counts the valid pair-hopping channels $(l_1, l_2)$ mapping
`j` to `i`. -/
theorem threeNucleonHamiltonian_apply (i j : Fin 6 → Bool) :
    threeNucleonHamiltonian i j =
      ∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
        if fermionPairCond l₁ l₂ j ∧ i = pairSwapState l₁ l₂ j then (1 : ℂ) else 0 := by
  have hcol : threeNucleonHamiltonian i j = (threeNucleonHamiltonian *ᵥ Pi.single j 1) i := by
    rw [Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hcol, threeNucleonHamiltonian_eq_sum_pair, Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  rw [pairCreate_mul_pairAnnihilate_mulVec_single, twoQubitPairSwap_mulVec_single]
  simp only [pairModeEven_eq_evenOrb, pairModeOdd_eq_oddOrb]
  change (if fermionPairCond l₁ l₂ j then
    Pi.single (M := fun _ ↦ ℂ) (pairSwapState l₁ l₂ j) 1 else 0) i = _
  by_cases h : fermionPairCond l₁ l₂ j <;> simp [h, Pi.single_apply]

private lemma pairSwapPerm_mod_two (p q : Fin 3) (k : Fin 6) :
    (pairSwapPerm p q k).1 % 2 = k.1 % 2 := by
  revert p q k; decide

/-- `threeNucleonHamiltonian` conserves both total nucleon number `nucleonCount` and doubled
angular momentum projection `twoMJ`, so distinct $(N, M_J)$ sectors are uncoupled invariant
subspaces. -/
theorem threeNucleonHamiltonian_conserves_qn {i j : Fin 6 → Bool}
    (hne : threeNucleonHamiltonian i j ≠ 0) :
    nucleonCount i = nucleonCount j ∧ twoMJ i = twoMJ j := by
  rw [threeNucleonHamiltonian_apply] at hne
  obtain ⟨l₁, _, hl₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨l₂, _, hl₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl₁
  split_ifs at hl₂ with h
  · rcases h with ⟨_, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [nucleonCount_def, nucleonCount_def]
      refine Finset.card_bij (fun k _ ↦ pairSwapPerm l₁ l₂ k) (fun k hk ↦ by simpa using hk)
        (fun k₁ _ k₂ _ heq ↦ (pairSwapPerm l₁ l₂).injective heq)
        (fun k hk ↦ ⟨(pairSwapPerm l₁ l₂).symm k, ?_, (pairSwapPerm l₁ l₂).apply_symm_apply k⟩)
      simpa [pairSwapState_apply] using hk
    · calc twoMJ (pairSwapState l₁ l₂ j)
          = ∑ k : Fin 6, if j (pairSwapPerm l₁ l₂ k) then
              (threeNucleonSPBasis (pairSwapPerm l₁ l₂ k)).twoMj else 0 := by
            rw [twoMJ_def]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [pairSwapState_apply, threeNucleonSPBasis_twoMj, threeNucleonSPBasis_twoMj,
              pairSwapPerm_mod_two]
        _ = twoMJ j := by
          rw [twoMJ_def]
          exact Equiv.sum_comp (pairSwapPerm l₁ l₂)
            (fun k ↦ if j k then (threeNucleonSPBasis k).twoMj else 0)
  · exact absurd rfl hl₂

/-! ### 3. Three-nucleon $M_J$ sector decomposition and analytical $9 \times 9$ matrix -/

/-- Six-qubit occupation bitstring with occupied single-particle orbitals `{a, b, c}`. -/
def threeOrbitalState (a b c : Fin 6) : Fin 6 → Bool :=
  fun i ↦ decide (i = a ∨ i = b ∨ i = c)

/-- Unique three-nucleon state `(1, 3, 5)` (`|010101⟩`) with $M_J = +3/2$ (`twoMJ = 3`). -/
def mjPlusThreeHalfState : Fin 6 → Bool := threeOrbitalState 1 3 5

/-- Unique three-nucleon state `(0, 2, 4)` (`|101010⟩`) with $M_J = -3/2$ (`twoMJ = -3`). -/
def mjMinusThreeHalfState : Fin 6 → Bool := threeOrbitalState 0 2 4

/-- There are $\binom{6}{3} = 20$ three-nucleon basis states in the six-spin-orbital Fock space. -/
theorem threeNucleon_card_eq_twenty :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3).card = 20 := by decide

/-- Every three-nucleon basis state has $2M_J \in \{3, 1, -1, -3\}$ ($M_J \in \{\pm 3/2, \pm
1/2\}$). -/
theorem threeNucleon_twoMJ_mem (j : Fin 6 → Bool) (hj : nucleonCount j = 3) :
    twoMJ j ∈ ({3, 1, -1, -3} : Finset ℤ) := by revert j hj; decide

/-- The $M_J = +3/2$ (`twoMJ = 3`) three-nucleon sector consists solely of `(1, 3, 5)`. -/
theorem threeNucleon_sector_plusThreeHalf :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = 3) =
      {mjPlusThreeHalfState} := by decide

/-- The $M_J = +3/2$ (`twoMJ = 3`) three-nucleon sector has dimension `1`. -/
theorem threeNucleon_card_plusThreeHalf :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = 3).card = 1 := by
  rw [threeNucleon_sector_plusThreeHalf, Finset.card_singleton]

/-- The $M_J = -3/2$ (`twoMJ = -3`) three-nucleon sector consists solely of `(0, 2, 4)`. -/
theorem threeNucleon_sector_minusThreeHalf :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = -3) =
      {mjMinusThreeHalfState} := by decide

/-- The $M_J = -3/2$ (`twoMJ = -3`) three-nucleon sector has dimension `1`. -/
theorem threeNucleon_card_minusThreeHalf :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = -3).card = 1 := by
  rw [threeNucleon_sector_minusThreeHalf, Finset.card_singleton]

/-- The $M_J = +1/2$ (`twoMJ = 1`) three-nucleon sector has dimension `9`. -/
theorem threeNucleon_card_plusHalf :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = 1).card = 9 := by
  decide

/-- The $M_J = -1/2$ (`twoMJ = -1`) three-nucleon sector has dimension `9`. -/
theorem threeNucleon_card_minusHalf :
    (Finset.univ.filter fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = -1).card = 9 := by
  decide

/-- Ordered enumeration of the nine $M_J = +1/2$ three-nucleon basis states:
`(0,1,3), (0,1,5), (0,3,5), (1,2,3), (1,2,5), (1,3,4), (1,4,5), (2,3,5), (3,4,5)`. -/
def mjPlusHalfStates : Fin 9 → (Fin 6 → Bool)
  | ⟨0, _⟩ => threeOrbitalState 0 1 3
  | ⟨1, _⟩ => threeOrbitalState 0 1 5
  | ⟨2, _⟩ => threeOrbitalState 0 3 5
  | ⟨3, _⟩ => threeOrbitalState 1 2 3
  | ⟨4, _⟩ => threeOrbitalState 1 2 5
  | ⟨5, _⟩ => threeOrbitalState 1 3 4
  | ⟨6, _⟩ => threeOrbitalState 1 4 5
  | ⟨7, _⟩ => threeOrbitalState 2 3 5
  | ⟨8, _⟩ => threeOrbitalState 3 4 5

/-- The nine basis states `mjPlusHalfStates` are pairwise distinct. -/
theorem mjPlusHalfStates_injective : Function.Injective mjPlusHalfStates := by decide

/-- Every state in `mjPlusHalfStates` has three nucleons and $2M_J = +1$. -/
theorem mjPlusHalfStates_mem_sector (k : Fin 9) :
    nucleonCount (mjPlusHalfStates k) = 3 ∧ twoMJ (mjPlusHalfStates k) = 1 := by
  revert k; decide

/-- The image of `mjPlusHalfStates` is the exact nine-dimensional $M_J = +1/2$ three-nucleon
subspace. -/
theorem image_mjPlusHalfStates_eq_sector :
    Finset.univ.image mjPlusHalfStates =
      Finset.univ.filter (fun j : Fin 6 → Bool ↦ nucleonCount j = 3 ∧ twoMJ j = 1) := by
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ ?_) ?_
  · rcases Finset.mem_image.mp hj with ⟨k, _, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mjPlusHalfStates_mem_sector k⟩
  · rw [threeNucleon_card_plusHalf, Finset.card_image_of_injective _ mjPlusHalfStates_injective,
      Finset.card_fin]

/-- Restriction of `threeNucleonHamiltonian` to the nine-dimensional $M_J = +1/2$ invariant
subspace ordered by `mjPlusHalfStates`. -/
noncomputable def mjPlusHalfBlockMatrix : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun r c ↦ threeNucleonHamiltonian (mjPlusHalfStates r) (mjPlusHalfStates c)

@[simp]
lemma mjPlusHalfBlockMatrix_apply (r c : Fin 9) :
    mjPlusHalfBlockMatrix r c =
      threeNucleonHamiltonian (mjPlusHalfStates r) (mjPlusHalfStates c) := by rfl

/-- Explicit $9 \times 9$ analytical target matrix for the $M_J = +1/2$ pairing Hamiltonian
sector, with unit blocks on `{(0, 8)}`, `{(1, 7)}`, and `{(3, 6)}` and zeros elsewhere. -/
def eq28TargetMatrix : Matrix (Fin 9) (Fin 9) ℂ :=
  Matrix.of fun r c ↦
    if (r = 0 ∨ r = 8) ∧ (c = 0 ∨ c = 8) then 1
    else if (r = 1 ∨ r = 7) ∧ (c = 1 ∨ c = 7) then 1
    else if (r = 3 ∨ r = 6) ∧ (c = 3 ∨ c = 6) then 1
    else 0

private def eq28TargetNat (r c : Fin 9) : ℕ :=
  if (r = 0 ∨ r = 8) ∧ (c = 0 ∨ c = 8) then 1
  else if (r = 1 ∨ r = 7) ∧ (c = 1 ∨ c = 7) then 1
  else if (r = 3 ∨ r = 6) ∧ (c = 3 ∨ c = 6) then 1
  else 0

private lemma mjPlusHalfBlockNat_eq (r c : Fin 9) :
    (∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
      if fermionPairCond l₁ l₂ (mjPlusHalfStates c) ∧
          mjPlusHalfStates r = pairSwapState l₁ l₂ (mjPlusHalfStates c)
      then (1 : ℕ) else 0) = eq28TargetNat r c := by
  revert r c; decide

/-- Analytical evaluation of the $9 \times 9$ $M_J = +1/2$ diagonal block of
`threeNucleonHamiltonian`: `mjPlusHalfBlockMatrix` equals `eq28TargetMatrix`. -/
theorem mjPlusHalfBlockMatrix_eq_eq28TargetMatrix :
    mjPlusHalfBlockMatrix = eq28TargetMatrix := by
  ext r c
  rw [mjPlusHalfBlockMatrix_apply, threeNucleonHamiltonian_apply]
  have hcast := congrArg (Nat.cast (R := ℂ)) (mjPlusHalfBlockNat_eq r c)
  push_cast at hcast
  rw [hcast]
  simp only [eq28TargetMatrix, eq28TargetNat, Matrix.of_apply]
  split_ifs <;> simp

/-! ### 4. Direct fermion-pair swap $O_C$ circuits and `(16, 5)` / `(16, 6)` block-encoding -/

/-- First two-bit selection index $l_1 = \ell_0 + 2 \ell_1 \in \{0, 1, 2, 3\}$ decoded from a
four-qubit selection register `ℓ : Fin 4 → Bool`. -/
def selPairFirst (ℓ : Fin 4 → Bool) : ℕ :=
  (if ℓ 0 then 1 else 0) + 2 * (if ℓ 1 then 1 else 0)

/-- Second two-bit selection index $l_2 = \ell_2 + 2 \ell_3 \in \{0, 1, 2, 3\}$ decoded from a
four-qubit selection register `ℓ : Fin 4 → Bool`. -/
def selPairSecond (ℓ : Fin 4 → Bool) : ℕ :=
  (if ℓ 2 then 1 else 0) + 2 * (if ℓ 3 then 1 else 0)

/-- Four-qubit binary encoding of `(l₁, l₂) ∈ Fin 3 × Fin 3` placing the two binary bits of `l₁`
on wires `0, 1` and the two binary bits of `l₂` on wires `2, 3`. -/
def pairSelBits (l₁ l₂ : Fin 3) : Fin 4 → Bool :=
  fun i ↦
    if i = 0 then Nat.testBit l₁.1 0
    else if i = 1 then Nat.testBit l₁.1 1
    else if i = 2 then Nat.testBit l₂.1 0
    else Nat.testBit l₂.1 1

/-- Lexicographic enumeration `(0,0), (0,1), (0,2), (1,0), ..., (2,2)` of the nine pairing terms. -/
def threeNucleonTerms (k : Fin 9) : Fin 3 × Fin 3 :=
  (⟨k.1 / 3, by omega⟩, ⟨k.1 % 3, by omega⟩)

/-- Decoding characterization of `pairSelBits`: `ℓ = pairSelBits l₁ l₂` iff its two 2-bit halves
decode to `l₁.1` and `l₂.1`. -/
theorem eq_pairSelBits_iff (ℓ : Fin 4 → Bool) (l₁ l₂ : Fin 3) :
    ℓ = pairSelBits l₁ l₂ ↔ selPairFirst ℓ = l₁.1 ∧ selPairSecond ℓ = l₂.1 := by
  revert ℓ l₁ l₂; decide

private lemma pairSelBits_threeNucleonTerms_injective :
    Function.Injective (fun k : Fin 9 ↦
      pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2) := by decide

/-- Five-ancilla structured workspace `(v, (ℓ, j))` with validation qubit `v : Bool`, four-qubit
selection register `ℓ : Fin 4 → Bool`, and six-qubit Fock register `j : Fin 6 → Bool`. -/
abbrev OCReg5 : Type := Bool × ((Fin 4 → Bool) × (Fin 6 → Bool))

private lemma threeNucPerm_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    (Matrix.of fun x y : α ↦ if x = σ y then (1 : ℂ) else 0) ∈ Matrix.unitaryGroup α ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ.symm x)
    (fun z _ hz ↦ by
      have hxz : x ≠ σ z := fun h ↦ hz (σ.symm_apply_apply z ▸ congrArg σ.symm h.symm)
      simp [hxz])
    (by simp)]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy, Ne.symm hxy]

private lemma threeNucPerm_mulVec_single {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (y : α) :
    (Matrix.of fun x z : α ↦ if x = σ z then (1 : ℂ) else 0) *ᵥ Pi.single y 1 =
      Pi.single (σ y) 1 := by
  ext x; rw [Matrix.mulVec_single_one, Matrix.col_apply]; simp [Pi.single_apply]

private lemma kronecker_mem_unitary {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] {U : Matrix α α ℂ} {V : Matrix β β ℂ}
    (hU : U ∈ Matrix.unitaryGroup α ℂ) (hV : V ∈ Matrix.unitaryGroup β ℂ) :
    U ⊗ₖ V ∈ Matrix.unitaryGroup (α × β) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU hV ⊢
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hU, hV,
    Matrix.one_kronecker_one]

private def pairBlock5Fun (l₁ l₂ : Fin 3) : OCReg5 → OCReg5
  | (v, (ℓ, j)) =>
    if ℓ = pairSelBits l₁ l₂ then
      if v = true then
        if fermionPairCond l₁ l₂ j then (false, (ℓ, pairSwapState l₁ l₂ j)) else (true, (ℓ, j))
      else
        if fermionPairCond l₂ l₁ j then (true, (ℓ, pairSwapState l₁ l₂ j)) else (false, (ℓ, j))
    else (v, (ℓ, j))

private lemma pairBlock5Fun_involutive (l₁ l₂ : Fin 3) (s : OCReg5) :
    pairBlock5Fun l₁ l₂ (pairBlock5Fun l₁ l₂ s) = s := by
  rcases s with ⟨v, ⟨ℓ, j⟩⟩
  by_cases hℓ : ℓ = pairSelBits l₁ l₂
  · cases v
    · by_cases hc : fermionPairCond l₂ l₁ j
      · have hc' : fermionPairCond l₁ l₂ (pairSwapState l₁ l₂ j) := by
          rw [pairSwapState, (pairSwapPerm_props l₁ l₂).2.2.2.2.1, ← pairSwapState]
          exact (fermionPairCond_pairSwapState l₂ l₁ j).mpr hc
        simp [pairBlock5Fun, hℓ, hc, hc', pairSwapState_involutive]
      · simp [pairBlock5Fun, hℓ, hc]
    · by_cases hc : fermionPairCond l₁ l₂ j
      · have hc' : fermionPairCond l₂ l₁ (pairSwapState l₁ l₂ j) :=
          (fermionPairCond_pairSwapState l₁ l₂ j).mpr hc
        simp [pairBlock5Fun, hℓ, hc, hc', pairSwapState_involutive]
      · simp [pairBlock5Fun, hℓ, hc]
  · simp [pairBlock5Fun, hℓ]

private def pairBlock5Perm (l₁ l₂ : Fin 3) : Equiv.Perm OCReg5 :=
  ⟨pairBlock5Fun l₁ l₂, pairBlock5Fun l₁ l₂,
    pairBlock5Fun_involutive l₁ l₂, pairBlock5Fun_involutive l₁ l₂⟩

/-- Five-ancilla unitary block $U_{l_1, l_2}$ on `OCReg5` flipping the validation qubit and
applying `pairSwapState l₁ l₂` when `ℓ = pairSelBits l₁ l₂` and `fermionPairCond l₁ l₂ j` holds. -/
def pairUBlock5 (l₁ l₂ : Fin 3) : Matrix OCReg5 OCReg5 ℂ :=
  Matrix.of fun s₁ s₂ ↦ if s₁ = pairBlock5Perm l₁ l₂ s₂ then 1 else 0

/-- Validation-qubit Pauli-$X$ initialization gate $X_v \otimes I$ on `OCReg5`. -/
def pauliXVal5 : Matrix OCReg5 OCReg5 ℂ :=
  pauliXBool ⊗ₖ (1 : Matrix ((Fin 4 → Bool) × (Fin 6 → Bool)) ((Fin 4 → Bool) × (Fin 6 → Bool)) ℂ)

/-- Five-ancilla sequential $O_C$ oracle applying $X_v$ followed by $U_{0,0}, U_{0,1}, \dots,
U_{2,2}$ on `OCReg5`. -/
def threeNucleonOC5 : Matrix OCReg5 OCReg5 ℂ :=
  (List.ofFn fun k : Fin 9 ↦
    pairUBlock5 (threeNucleonTerms k).1 (threeNucleonTerms k).2).reverse.prod * pauliXVal5

/-- Selection-register diffusion operator $I_v \otimes D_{16} \otimes I_6$ on `OCReg5`. -/
noncomputable def diffusionOC5 : Matrix OCReg5 OCReg5 ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ
    (diffusionOp 4 ⊗ₖ (1 : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ))

/-- Equivalence flattening `(v, ℓ) : Bool × (Fin 4 → Bool)` into `Fin 5 → Bool`. -/
def ancilla5Equiv : Bool × (Fin 4 → Bool) ≃ (Fin 5 → Bool) where
  toFun := fun (v, ℓ) i ↦ if h : i.1 = 0 then v else ℓ ⟨i.1 - 1, by omega⟩
  invFun := fun b ↦ (b 0, fun r ↦ b ⟨r.1 + 1, by omega⟩)
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (by ext r; fin_cases r <;> rfl)
  right_inv := fun b ↦ by ext i; fin_cases i <;> rfl

/-- Five-ancilla unitary block-encoding circuit $(I_v \otimes D_{16} \otimes I_6) O_C
(I_v \otimes D_{16} \otimes I_6)$ reindexed onto `(Fin 5 → Bool) × (Fin 6 → Bool)`. -/
noncomputable def threeNucleonCircuit5 :
    Matrix ((Fin 5 → Bool) × (Fin 6 → Bool)) ((Fin 5 → Bool) × (Fin 6 → Bool)) ℂ :=
  (diffusionOC5 * threeNucleonOC5 * diffusionOC5).reindex
    ((Equiv.prodAssoc Bool (Fin 4 → Bool) (Fin 6 → Bool)).symm.trans
      (ancilla5Equiv.prodCongr (Equiv.refl _)))
    ((Equiv.prodAssoc Bool (Fin 4 → Bool) (Fin 6 → Bool)).symm.trans
      (ancilla5Equiv.prodCongr (Equiv.refl _)))

private def pairDiag6Perm (ℓ₀ : Fin 4 → Bool) (p : Fin 3) : Equiv.Perm (OCReg 4 6) where
  toFun := fun (v, a, ℓ, j) ↦
    (if ℓ = ℓ₀ ∧ j (evenOrb p) = true ∧ j (oddOrb p) = true then !v else v, a, ℓ, j)
  invFun := fun (v, a, ℓ, j) ↦
    (if ℓ = ℓ₀ ∧ j (evenOrb p) = true ∧ j (oddOrb p) = true then !v else v, a, ℓ, j)
  left_inv := fun ⟨_, _, _, _⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨_, _, _, _⟩ ↦ by dsimp only; split_ifs <;> simp

private def pairOff1Perm (ℓ₀ : Fin 4 → Bool) (l₁ l₂ : Fin 3) : Equiv.Perm (OCReg 4 6) where
  toFun := fun (v, a, ℓ, j) ↦
    (v, if v = true ∧ ℓ = ℓ₀ ∧ (j (evenOrb l₁) = false ∧ j (oddOrb l₁) = false) ∧
      (j (evenOrb l₂) = true ∧ j (oddOrb l₂) = true) then !a else a, ℓ, j)
  invFun := fun (v, a, ℓ, j) ↦
    (v, if v = true ∧ ℓ = ℓ₀ ∧ (j (evenOrb l₁) = false ∧ j (oddOrb l₁) = false) ∧
      (j (evenOrb l₂) = true ∧ j (oddOrb l₂) = true) then !a else a, ℓ, j)
  left_inv := fun ⟨_, _, _, _⟩ ↦ by dsimp only; split_ifs <;> simp
  right_inv := fun ⟨_, _, _, _⟩ ↦ by dsimp only; split_ifs <;> simp

/-- Diagonal gate-level $U_{p, p}$ block on `OCReg 4 6`: multi-controlled NOT flipping `v` when
`ℓ = ℓ₀` and spin-orbitals `2p` and `2p + 1` are both occupied. -/
def pairUBlockDiag (ℓ₀ : Fin 4 → Bool) (p : Fin 3) : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  Matrix.of fun s₁ s₂ ↦ if s₁ = pairDiag6Perm ℓ₀ p s₂ then 1 else 0

/-- Slice 1 of the off-diagonal gate-level $U_{l_1, l_2}$ block on `OCReg 4 6`: multi-controlled
NOT flipping controlling ancilla `a` when `v = true`, `ℓ = ℓ₀`, pair `l₁` is vacant, and pair
`l₂` is doubly occupied. -/
def pairOffGate1 (ℓ₀ : Fin 4 → Bool) (l₁ l₂ : Fin 3) : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  Matrix.of fun s₁ s₂ ↦ if s₁ = pairOff1Perm ℓ₀ l₁ l₂ s₂ then 1 else 0

/-- Slice 2 of the off-diagonal gate-level $U_{l_1, l_2}$ block on `OCReg 4 6`: controlled
two-qubit fermion-pair swap applying `twoQubitPairSwap l₁ l₂` when `a = true`. -/
def pairOffGate2 (l₁ l₂ : Fin 3) : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ
    controlledGate (fun a : Bool ↦ a = true)
      ((1 : Matrix (Fin 4 → Bool) (Fin 4 → Bool) ℂ) ⊗ₖ twoQubitPairSwap l₁ l₂)

/-- Off-diagonal gate-level $U_{l_1, l_2}$ block on `OCReg 4 6` composing `pairOffGate1`,
`pairOffGate2`, `uOffGate3 4 6`, and `uOffGate4 4 6 (pairSelBits l₁ l₂)`. -/
def pairUBlockOffDiag6 (l₁ l₂ : Fin 3) : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  uOffGate4 4 6 (pairSelBits l₁ l₂) * uOffGate3 4 6 *
    pairOffGate2 l₁ l₂ * pairOffGate1 (pairSelBits l₁ l₂) l₁ l₂

/-- Unified gate-level $U_{l_1, l_2}$ block on `OCReg 4 6`. -/
def pairUBlock6 (l₁ l₂ : Fin 3) : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  if l₁ = l₂ then pairUBlockDiag (pairSelBits l₁ l₁) l₁ else pairUBlockOffDiag6 l₁ l₂

/-- Six-ancilla sequential gate-level $O_C$ oracle on `OCReg 4 6`. -/
def threeNucleonOC6 : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  (List.ofFn fun k : Fin 9 ↦
    pairUBlock6 (threeNucleonTerms k).1 (threeNucleonTerms k).2).reverse.prod * pauliXVal 4 6

/-- Selection-register diffusion operator $I_v \otimes I_a \otimes D_{16} \otimes I_6$ on
`OCReg 4 6`. -/
noncomputable def diffusionOC6 : Matrix (OCReg 4 6) (OCReg 4 6) ℂ :=
  (1 : Matrix Bool Bool ℂ) ⊗ₖ
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ
      (diffusionOp 4 ⊗ₖ (1 : Matrix (Fin 6 → Bool) (Fin 6 → Bool) ℂ)))

/-- Equivalence flattening `(v, a, ℓ) : Bool × Bool × (Fin 4 → Bool)` into `Fin 6 → Bool`. -/
def ancilla6Equiv : (Bool × (Bool × (Fin 4 → Bool))) ≃ (Fin 6 → Bool) where
  toFun := fun (v, a, ℓ) i ↦
    if i.1 = 0 then v else if i.1 = 1 then a else ℓ ⟨i.1 - 2, by omega⟩
  invFun := fun b ↦ (b 0, b 1, fun r ↦ b ⟨r.1 + 2, by omega⟩)
  left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (by ext r; fin_cases r <;> rfl))
  right_inv := fun b ↦ by ext i; fin_cases i <;> rfl

private def ocReg6Equiv : OCReg 4 6 ≃ ((Fin 6 → Bool) × (Fin 6 → Bool)) where
  toFun := fun (v, a, ℓ, j) ↦ (ancilla6Equiv (v, a, ℓ), j)
  invFun := fun (b, j) ↦
    let ⟨v, a, ℓ⟩ := ancilla6Equiv.symm b
    (v, a, ℓ, j)
  left_inv := fun ⟨_, _, _, _⟩ ↦ by simp
  right_inv := fun ⟨_, _⟩ ↦ by simp

/-- Six-ancilla gate-level unitary block-encoding circuit on `(Fin 6 → Bool) × (Fin 6 → Bool)`. -/
noncomputable def threeNucleonCircuit6 :
    Matrix ((Fin 6 → Bool) × (Fin 6 → Bool)) ((Fin 6 → Bool) × (Fin 6 → Bool)) ℂ :=
  (diffusionOC6 * threeNucleonOC6 * diffusionOC6).reindex ocReg6Equiv ocReg6Equiv

/-! ### 5. Unitarity, sequential $O_C$ dynamics, state evolution, and block-encoding -/

private lemma list_reverse_prod_mulVec_of_forall_fix {S : Type*} [Fintype S] [DecidableEq S]
    (Us : List (Matrix S S ℂ)) (s : S)
    (hfix : ∀ U ∈ Us, U *ᵥ Pi.single s 1 = Pi.single s 1) :
    Us.reverse.prod *ᵥ Pi.single s 1 = Pi.single s 1 := by
  induction Us with
  | nil => rw [List.reverse_nil, List.prod_nil, Matrix.one_mulVec]
  | cons U tail ih =>
    rw [List.reverse_cons, List.prod_append, List.prod_singleton, ← Matrix.mulVec_mulVec,
      hfix U List.mem_cons_self, ih (fun V hV ↦ hfix V (List.mem_cons_of_mem U hV))]

private lemma list_ofFn_reverse_prod_mulVec_single_at {S : Type*} [Fintype S] [DecidableEq S]
    {L : ℕ} (U : Fin L → Matrix S S ℂ) (k₀ : Fin L) (s₀ s₁ : S)
    (hstep : U k₀ *ᵥ Pi.single s₀ 1 = Pi.single s₁ 1)
    (hfix₀ : ∀ k : Fin L, k ≠ k₀ → U k *ᵥ Pi.single s₀ 1 = Pi.single s₀ 1)
    (hfix₁ : ∀ k : Fin L, k ≠ k₀ → U k *ᵥ Pi.single s₁ 1 = Pi.single s₁ 1) :
    (List.ofFn U).reverse.prod *ᵥ Pi.single s₀ 1 = Pi.single s₁ 1 := by
  induction L with
  | zero => exact Fin.elim0 k₀
  | succ L ih =>
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      ← Matrix.mulVec_mulVec]
    rcases Fin.eq_zero_or_eq_succ k₀ with rfl | ⟨k₀', rfl⟩
    · rw [hstep]
      exact list_reverse_prod_mulVec_of_forall_fix _ s₁ fun V hV ↦ by
        rcases List.mem_ofFn.mp hV with ⟨k, rfl⟩
        exact hfix₁ k.succ (Fin.succ_ne_zero k)
    · rw [hfix₀ 0 (Fin.succ_ne_zero k₀').symm]
      exact ih (fun k ↦ U k.succ) k₀' hstep
        (fun k hk ↦ hfix₀ k.succ (Fin.succ_inj.ne.mpr hk))
        (fun k hk ↦ hfix₁ k.succ (Fin.succ_inj.ne.mpr hk))

private lemma pauliXVal5_mulVec_single (v : Bool) (ℓ : Fin 4 → Bool) (j : Fin 6 → Bool) :
    pauliXVal5 *ᵥ Pi.single (v, (ℓ, j)) 1 = Pi.single (!v, (ℓ, j)) 1 := by
  ext ⟨v', ⟨ℓ', j'⟩⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, pauliXVal5, Matrix.kronecker_apply,
    pauliXBool_apply, Matrix.one_apply]
  by_cases hv : v' = !v
  · subst hv
    by_cases hrest : (ℓ', j') = (ℓ, j)
    · rcases Prod.mk.inj hrest with ⟨rfl, rfl⟩; cases v <;> simp
    · simp [hrest, Prod.ext_iff]
  · have hv' : (v' != v) = false := by cases v <;> cases v' <;> simp_all
    simp [hv, hv', Prod.ext_iff]

private lemma pairUBlock5_mulVec_true (l₁ l₂ : Fin 3) (ℓ : Fin 4 → Bool) (j : Fin 6 → Bool) :
    pairUBlock5 l₁ l₂ *ᵥ Pi.single (true, (ℓ, j)) 1 =
      if ℓ = pairSelBits l₁ l₂ ∧ fermionPairCond l₁ l₂ j then
        Pi.single (false, (ℓ, pairSwapState l₁ l₂ j)) 1
      else Pi.single (true, (ℓ, j)) 1 := by
  rw [pairUBlock5, threeNucPerm_mulVec_single]
  change Pi.single (pairBlock5Fun l₁ l₂ (true, (ℓ, j))) 1 = _
  by_cases hℓ : ℓ = pairSelBits l₁ l₂ <;> by_cases hc : fermionPairCond l₁ l₂ j <;>
    simp [pairBlock5Fun, hℓ, hc]

private lemma pairUBlock5_mulVec_ne {l₁ l₂ : Fin 3} {ℓ : Fin 4 → Bool}
    (hne : ℓ ≠ pairSelBits l₁ l₂) (v : Bool) (j : Fin 6 → Bool) :
    pairUBlock5 l₁ l₂ *ᵥ Pi.single (v, (ℓ, j)) 1 = Pi.single (v, (ℓ, j)) 1 := by
  rw [pairUBlock5, threeNucPerm_mulVec_single]
  change Pi.single (pairBlock5Fun l₁ l₂ (v, (ℓ, j))) 1 = _
  simp [pairBlock5Fun, hne]

private lemma pairOffGate2_mulVec_single (l₁ l₂ : Fin 3) (v a : Bool) (ℓ : Fin 4 → Bool)
    (j : Fin 6 → Bool) :
    pairOffGate2 l₁ l₂ *ᵥ Pi.single (v, a, ℓ, j) 1 =
      Pi.single (v, a, ℓ, if a = true then pairSwapState l₁ l₂ j else j) 1 := by
  ext ⟨v', a', ℓ', j'⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, pairOffGate2, Matrix.kronecker_apply,
    controlledGate_apply, Matrix.one_apply]
  have hswap : twoQubitPairSwap l₁ l₂ j' j =
      if j' = pairSwapState l₁ l₂ j then (1 : ℂ) else 0 := by
    have hcol := congrFun (twoQubitPairSwap_mulVec_single l₁ l₂ j) j'
    rw [Matrix.mulVec_single_one, Matrix.col_apply] at hcol
    rw [hcol]
    simp only [pairModeEven_eq_evenOrb, pairModeOdd_eq_oddOrb]
    change (Pi.single (M := fun _ ↦ ℂ) (pairSwapState l₁ l₂ j) 1) j' = _
    simp [Pi.single_apply]
  by_cases hv : v' = v
  · subst hv
    by_cases ha : a' = a
    · subst ha
      cases a'
      · simp [Matrix.one_apply, Pi.single_apply, Prod.ext_iff]
      · simp only [↓reduceIte, Matrix.kronecker_apply, Matrix.one_apply, hswap, Pi.single_apply,
          Prod.ext_iff, true_and]
        by_cases hℓ : ℓ' = ℓ <;> by_cases hj : j' = pairSwapState l₁ l₂ j <;> simp [hℓ, hj]
    · simp [ha, Prod.ext_iff]
  · simp [hv, Prod.ext_iff]

private lemma pairUBlock6_mulVec_true_false (l₁ l₂ : Fin 3) (ℓ : Fin 4 → Bool)
    (j : Fin 6 → Bool) :
    pairUBlock6 l₁ l₂ *ᵥ Pi.single (true, false, ℓ, j) 1 =
      if ℓ = pairSelBits l₁ l₂ ∧ fermionPairCond l₁ l₂ j then
        Pi.single (false, false, ℓ, pairSwapState l₁ l₂ j) 1
      else Pi.single (true, false, ℓ, j) 1 := by
  unfold pairUBlock6
  by_cases hll : l₁ = l₂
  · subst hll
    simp only [↓reduceIte]
    rw [pairUBlockDiag, threeNucPerm_mulVec_single]
    simp only [pairDiag6Perm, fermionPairCond_iff, true_or, and_true, pairSwapState_self]
    by_cases hℓ : ℓ = pairSelBits l₁ l₁ <;>
      by_cases hc : j (evenOrb l₁) = true ∧ j (oddOrb l₁) = true <;> simp [hℓ, hc]
  · simp only [hll, ↓reduceIte, pairUBlockOffDiag6, fermionPairCond_iff, false_or]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pairOffGate1,
      threeNucPerm_mulVec_single, pairOffGate2_mulVec_single, uOffGate3_mulVec_single,
      uOffGate4_mulVec_single]
    simp only [pairOff1Perm]
    by_cases hℓ : ℓ = pairSelBits l₁ l₂
    · subst hℓ
      by_cases hc : (j (evenOrb l₂) = true ∧ j (oddOrb l₂) = true) ∧
          (j (evenOrb l₁) = false ∧ j (oddOrb l₁) = false)
      · rcases hc with ⟨hc₂, hc₁⟩; simp [hc₁, hc₂]
      · have hc' : ¬((j (evenOrb l₁) = false ∧ j (oddOrb l₁) = false) ∧
            (j (evenOrb l₂) = true ∧ j (oddOrb l₂) = true)) := fun ⟨h1, h2⟩ ↦ hc ⟨h2, h1⟩
        simp [hc, hc']
    · simp [hℓ]

private lemma pairUBlock6_mulVec_ne_false {l₁ l₂ : Fin 3} {ℓ : Fin 4 → Bool}
    (hne : ℓ ≠ pairSelBits l₁ l₂) (v : Bool) (j : Fin 6 → Bool) :
    pairUBlock6 l₁ l₂ *ᵥ Pi.single (v, false, ℓ, j) 1 = Pi.single (v, false, ℓ, j) 1 := by
  unfold pairUBlock6
  by_cases hll : l₁ = l₂
  · subst hll
    simp only [↓reduceIte]
    rw [pairUBlockDiag, threeNucPerm_mulVec_single]
    simp [pairDiag6Perm, hne]
  · simp only [hll, ↓reduceIte, pairUBlockOffDiag6]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, pairOffGate1,
      threeNucPerm_mulVec_single, pairOffGate2_mulVec_single, uOffGate3_mulVec_single,
      uOffGate4_mulVec_single]
    simp [pairOff1Perm, hne]

private lemma threeNucleonOC5_mulVec_single (ℓ : Fin 4 → Bool) (j : Fin 6 → Bool) :
    threeNucleonOC5 *ᵥ Pi.single (false, (ℓ, j)) 1 =
      if h : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 then
        let p := (threeNucleonTerms h.choose).1
        let q := (threeNucleonTerms h.choose).2
        if fermionPairCond p q j then Pi.single (false, (ℓ, pairSwapState p q j)) 1
        else Pi.single (true, (ℓ, j)) 1
      else Pi.single (true, (ℓ, j)) 1 := by
  rw [threeNucleonOC5, ← Matrix.mulVec_mulVec, pauliXVal5_mulVec_single]
  simp only [Bool.not_false]
  by_cases hex : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
  · simp only [hex, ↓reduceDIte]
    set k₀ := hex.choose
    have hk₀ : ℓ = pairSelBits (threeNucleonTerms k₀).1 (threeNucleonTerms k₀).2 := hex.choose_spec
    have hne : ∀ k : Fin 9, k ≠ k₀ →
        ℓ ≠ pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 :=
      fun k hk hℓ' ↦ hk (pairSelBits_threeNucleonTerms_injective (hk₀.symm.trans hℓ').symm)
    by_cases hc : fermionPairCond (threeNucleonTerms k₀).1 (threeNucleonTerms k₀).2 j
    · simp only [hc, ↓reduceIte]
      exact list_ofFn_reverse_prod_mulVec_single_at _ k₀ _ _
        (by rw [pairUBlock5_mulVec_true]; simp [hk₀, hc])
        (fun k hk ↦ pairUBlock5_mulVec_ne (hne k hk) true j)
        (fun k hk ↦ pairUBlock5_mulVec_ne (hne k hk) false _)
    · simp only [hc, ↓reduceIte]
      exact list_ofFn_reverse_prod_mulVec_single_at _ k₀ _ _
        (by rw [pairUBlock5_mulVec_true]; simp [hc])
        (fun k hk ↦ pairUBlock5_mulVec_ne (hne k hk) true j)
        (fun k hk ↦ pairUBlock5_mulVec_ne (hne k hk) true j)
  · simp only [hex, ↓reduceDIte]
    exact list_reverse_prod_mulVec_of_forall_fix _ _ fun U hU ↦ by
      rcases List.mem_ofFn.mp hU with ⟨k, rfl⟩
      exact pairUBlock5_mulVec_ne (fun h ↦ hex ⟨k, h⟩) true j

private lemma threeNucleonOC6_mulVec_single (ℓ : Fin 4 → Bool) (j : Fin 6 → Bool) :
    threeNucleonOC6 *ᵥ Pi.single (false, false, ℓ, j) 1 =
      if h : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 then
        let p := (threeNucleonTerms h.choose).1
        let q := (threeNucleonTerms h.choose).2
        if fermionPairCond p q j then Pi.single (false, false, ℓ, pairSwapState p q j) 1
        else Pi.single (true, false, ℓ, j) 1
      else Pi.single (true, false, ℓ, j) 1 := by
  rw [threeNucleonOC6, ← Matrix.mulVec_mulVec, pauliXVal_mulVec_single]
  simp only [Bool.not_false]
  by_cases hex : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
  · simp only [hex, ↓reduceDIte]
    set k₀ := hex.choose
    have hk₀ : ℓ = pairSelBits (threeNucleonTerms k₀).1 (threeNucleonTerms k₀).2 := hex.choose_spec
    have hne : ∀ k : Fin 9, k ≠ k₀ →
        ℓ ≠ pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 :=
      fun k hk hℓ' ↦ hk (pairSelBits_threeNucleonTerms_injective (hk₀.symm.trans hℓ').symm)
    by_cases hc : fermionPairCond (threeNucleonTerms k₀).1 (threeNucleonTerms k₀).2 j
    · simp only [hc, ↓reduceIte]
      exact list_ofFn_reverse_prod_mulVec_single_at _ k₀ _ _
        (by rw [pairUBlock6_mulVec_true_false]; simp [hk₀, hc])
        (fun k hk ↦ pairUBlock6_mulVec_ne_false (hne k hk) true j)
        (fun k hk ↦ pairUBlock6_mulVec_ne_false (hne k hk) false _)
    · simp only [hc, ↓reduceIte]
      exact list_ofFn_reverse_prod_mulVec_single_at _ k₀ _ _
        (by rw [pairUBlock6_mulVec_true_false]; simp [hc])
        (fun k hk ↦ pairUBlock6_mulVec_ne_false (hne k hk) true j)
        (fun k hk ↦ pairUBlock6_mulVec_ne_false (hne k hk) true j)
  · simp only [hex, ↓reduceDIte]
    exact list_reverse_prod_mulVec_of_forall_fix _ _ fun U hU ↦ by
      rcases List.mem_ofFn.mp hU with ⟨k, rfl⟩
      exact pairUBlock6_mulVec_ne_false (fun h ↦ hex ⟨k, h⟩) true j

private lemma inv_sqrt_two_pow_four : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = (1 / 4 : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num), Complex.ofReal_ofNat]
  have h4 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = 4 := by
    calc ((Real.sqrt 2 : ℝ) : ℂ) ^ 4 = (((Real.sqrt 2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
      _ = 4 := by rw [hsq]; norm_num
  rw [inv_pow, h4, one_div]

private lemma diffusionOp4_zero_left (ℓ : Fin 4 → Bool) :
    diffusionOp 4 (fun _ ↦ false) ℓ = (1 / 4 : ℂ) := by
  rw [diffusionOp_apply]
  have hterm : ∀ r : Fin 4, hadamardBool false (ℓ r) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun r ↦ by
    cases ℓ r <;> simp [hadamardBool_apply]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_sqrt_two_pow_four]

private lemma diffusionOp4_zero_right (ℓ : Fin 4 → Bool) :
    diffusionOp 4 ℓ (fun _ ↦ false) = (1 / 4 : ℂ) := by
  rw [diffusionOp_apply]
  have hterm : ∀ r : Fin 4, hadamardBool (ℓ r) false = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := fun r ↦ by
    cases ℓ r <;> simp [hadamardBool_apply]
  simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_sqrt_two_pow_four]

private lemma diffusionOC5_mulVec_zero (j : Fin 6 → Bool) :
    diffusionOC5 *ᵥ Pi.single (false, (fun _ : Fin 4 ↦ false, j)) 1 =
      (1 / 4 : ℂ) • ∑ ℓ : Fin 4 → Bool, Pi.single (false, (ℓ, j)) 1 := by
  ext ⟨v, ⟨ℓ, i⟩⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, diffusionOC5]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, diffusionOp4_zero_right, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℓ (fun ℓ' _ hℓ' ↦ by simp [Prod.ext_iff, hℓ'.symm]) (by simp)]
  by_cases hv : v = false <;> by_cases hi : i = j <;> simp [hv, hi, Prod.ext_iff]

private lemma diffusionOC6_mulVec_zero (j : Fin 6 → Bool) :
    diffusionOC6 *ᵥ Pi.single (false, false, fun _ : Fin 4 ↦ false, j) 1 =
      (1 / 4 : ℂ) • ∑ ℓ : Fin 4 → Bool, Pi.single (false, false, ℓ, j) 1 := by
  ext ⟨v, a, ℓ, i⟩
  rw [Matrix.mulVec_single_one, Matrix.col_apply, diffusionOC6]
  simp only [Matrix.kronecker_apply, Matrix.one_apply, diffusionOp4_zero_right, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul]
  rw [Finset.sum_eq_single ℓ (fun ℓ' _ hℓ' ↦ by simp [Prod.ext_iff, hℓ'.symm]) (by simp)]
  by_cases hv : v = false <;> by_cases ha : a = false <;> by_cases hi : i = j <;>
    simp [hv, ha, hi, Prod.ext_iff]

/-- Step 1 of the state-evolution verification on $|110100\rangle$: applying
$(X_v \otimes D_{16} \otimes I_6)$ to $|0\rangle|0^4\rangle|110100\rangle$ prepares the uniform
superposition $\frac{1}{4}\sum_{\ell} |1\rangle|\ell\rangle|110100\rangle$. -/
theorem threeNucleonOC5_step_init :
    (pauliXVal5 * diffusionOC5) *ᵥ
        Pi.single (false, (fun _ : Fin 4 ↦ false, mjPlusHalfStates 0)) 1 =
      (1 / 4 : ℂ) • ∑ ℓ : Fin 4 → Bool, Pi.single (true, (ℓ, mjPlusHalfStates 0)) 1 := by
  rw [← Matrix.mulVec_mulVec, diffusionOC5_mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp_rw [pauliXVal5_mulVec_single]
  rfl

/-- Step 2 of the state-evolution verification on $|110100\rangle$: $U_{0, 0}$ flips the validation
qubit on branch $\ell = (0, 0)$ to $|0\rangle$ while leaving all other 15 branches in
$|1\rangle$. -/
theorem threeNucleonOC5_step_u00 :
    pairUBlock5 0 0 *ᵥ
        ((1 / 4 : ℂ) • ∑ ℓ : Fin 4 → Bool, Pi.single (true, (ℓ, mjPlusHalfStates 0)) 1) =
      (1 / 4 : ℂ) • (Pi.single (false, (pairSelBits 0 0, mjPlusHalfStates 0)) 1 +
        ∑ ℓ ∈ Finset.univ.erase (pairSelBits 0 0),
          Pi.single (true, (ℓ, mjPlusHalfStates 0)) 1) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_sum,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (pairSelBits 0 0))]
  congr 1
  have hc00 : fermionPairCond 0 0 (mjPlusHalfStates 0) := by decide
  rw [pairUBlock5_mulVec_true, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨rfl, hc00⟩ h),
    pairSwapState_self]
  congr 1
  exact Finset.sum_congr rfl fun ℓ hℓ ↦ pairUBlock5_mulVec_ne (Finset.ne_of_mem_erase hℓ) true _

/-- Step 3 of the state-evolution verification on $|110100\rangle$: $U_{0, 1}$ acts as the identity
on the post-$U_{0, 0}$ superposition because orbital pair `1` (`(2, 3)`) is singly rather than
doubly occupied in $|110100\rangle$. -/
theorem threeNucleonOC5_step_u01 :
    pairUBlock5 0 1 *ᵥ
        ((1 / 4 : ℂ) • (Pi.single (false, (pairSelBits 0 0, mjPlusHalfStates 0)) 1 +
          ∑ ℓ ∈ Finset.univ.erase (pairSelBits 0 0),
            Pi.single (true, (ℓ, mjPlusHalfStates 0)) 1)) =
      (1 / 4 : ℂ) • (Pi.single (false, (pairSelBits 0 0, mjPlusHalfStates 0)) 1 +
        ∑ ℓ ∈ Finset.univ.erase (pairSelBits 0 0),
          Pi.single (true, (ℓ, mjPlusHalfStates 0)) 1) := by
  rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sum]
  congr 1
  have hne01 : pairSelBits 0 0 ≠ pairSelBits 0 1 := by decide
  have hc01 : ¬fermionPairCond 0 1 (mjPlusHalfStates 0) := by decide
  rw [pairUBlock5_mulVec_ne hne01]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [pairUBlock5_mulVec_true, ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hc01)]

/-- Complete pre-diffusion $O_C$ output on $|110100\rangle$: exactly two branches flip `v` to
`false`, namely `(0, 0)` keeping `mjPlusHalfStates 0` (`|110100⟩`) and `(2, 0)` producing
`mjPlusHalfStates 8` (`|000111⟩`), while the remaining 14 branches keep `v = true`. -/
theorem threeNucleonOC5_step_final :
    (threeNucleonOC5 * diffusionOC5) *ᵥ
        Pi.single (false, (fun _ : Fin 4 ↦ false, mjPlusHalfStates 0)) 1 =
      (1 / 4 : ℂ) • (Pi.single (false, (pairSelBits 0 0, mjPlusHalfStates 0)) 1 +
        Pi.single (false, (pairSelBits 2 0, mjPlusHalfStates 8)) 1 +
        ∑ ℓ ∈ Finset.univ.filter (fun ℓ ↦ ℓ ≠ pairSelBits 0 0 ∧ ℓ ≠ pairSelBits 2 0),
          Pi.single (true, (ℓ, mjPlusHalfStates 0)) 1) := by
  rw [← Matrix.mulVec_mulVec, diffusionOC5_mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_sum]
  congr 1
  have hne : pairSelBits 0 0 ≠ pairSelBits 2 0 := by decide
  have hsplit : (Finset.univ : Finset (Fin 4 → Bool)) =
      insert (pairSelBits 0 0) (insert (pairSelBits 2 0)
        (Finset.univ.filter fun ℓ ↦ ℓ ≠ pairSelBits 0 0 ∧ ℓ ≠ pairSelBits 2 0)) := by
    ext ℓ; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and]; tauto
  conv_lhs => rw [hsplit]
  rw [Finset.sum_insert (by simp [hne]), Finset.sum_insert (by simp), ← add_assoc]
  have h00 : threeNucleonOC5 *ᵥ Pi.single (false, (pairSelBits 0 0, mjPlusHalfStates 0)) 1 =
      Pi.single (false, (pairSelBits 0 0, mjPlusHalfStates 0)) 1 := by
    rw [threeNucleonOC5_mulVec_single]
    have hex0 : ∃ k : Fin 9,
        pairSelBits 0 0 = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 := ⟨0, rfl⟩
    simp only [hex0, ↓reduceDIte]
    have hk : hex0.choose = 0 := pairSelBits_threeNucleonTerms_injective hex0.choose_spec.symm
    have hc : fermionPairCond 0 0 (mjPlusHalfStates 0) := by decide
    rw [hk]
    simp [threeNucleonTerms, hc, pairSwapState_self]
  have h20 : threeNucleonOC5 *ᵥ Pi.single (false, (pairSelBits 2 0, mjPlusHalfStates 0)) 1 =
      Pi.single (false, (pairSelBits 2 0, mjPlusHalfStates 8)) 1 := by
    rw [threeNucleonOC5_mulVec_single]
    have hex6 : ∃ k : Fin 9,
        pairSelBits 2 0 = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 := ⟨6, rfl⟩
    simp only [hex6, ↓reduceDIte]
    have hk : hex6.choose = 6 := pairSelBits_threeNucleonTerms_injective hex6.choose_spec.symm
    have hc : fermionPairCond 2 0 (mjPlusHalfStates 0) := by decide
    have hsw : pairSwapState 2 0 (mjPlusHalfStates 0) = mjPlusHalfStates 8 := by decide
    rw [hk]
    change (if fermionPairCond 2 0 (mjPlusHalfStates 0) then
      Pi.single (false, (pairSelBits 2 0, pairSwapState 2 0 (mjPlusHalfStates 0))) 1 else _) = _
    simp [hc, hsw]
  rw [h00, h20]
  congr 1
  refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
  rcases (Finset.mem_filter.mp hℓ).2 with ⟨hne0, hne6⟩
  rw [threeNucleonOC5_mulVec_single]
  by_cases hex : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
  · simp only [hex, ↓reduceDIte]
    have hk0 : hex.choose ≠ 0 := fun h ↦ hne0 (by rw [hex.choose_spec, h]; rfl)
    have hk6 : hex.choose ≠ 6 := fun h ↦ hne6 (by rw [hex.choose_spec, h]; rfl)
    have hnc : ∀ k : Fin 9, k ≠ 0 → k ≠ 6 →
        ¬fermionPairCond (threeNucleonTerms k).1 (threeNucleonTerms k).2
          (mjPlusHalfStates 0) := by decide
    exact ite_eq_right_iff.mpr fun hc ↦ absurd hc (hnc hex.choose hk0 hk6)
  · simp [hex]

private lemma sum_sel_eq_hamiltonian_entry (i j : Fin 6 → Bool) :
    (∑ ℓ : Fin 4 → Bool,
      if h : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 then
        if fermionPairCond (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j ∧
            i = pairSwapState (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j then
          (1 / 4 : ℂ)
        else 0
      else 0) = (1 / 4 : ℂ) * threeNucleonHamiltonian i j := by
  let f : Fin 9 → Fin 4 → Bool := fun k ↦
    pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
  have hsub : (∑ ℓ : Fin 4 → Bool,
      if h : ∃ k : Fin 9, ℓ = f k then
        if fermionPairCond (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j ∧
            i = pairSwapState (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j then
          (1 / 4 : ℂ)
        else 0
      else 0) =
      ∑ k : Fin 9,
        if fermionPairCond (threeNucleonTerms k).1 (threeNucleonTerms k).2 j ∧
            i = pairSwapState (threeNucleonTerms k).1 (threeNucleonTerms k).2 j then
          (1 / 4 : ℂ)
        else 0 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) (fun ℓ _ hnot ↦ by
      have hex : ¬∃ k : Fin 9, ℓ = f k := fun ⟨k, hk⟩ ↦
        hnot (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk.symm⟩)
      exact dite_eq_right_iff.mpr fun h ↦ absurd h hex)]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h ↦ pairSelBits_threeNucleonTerms_injective h)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hex : ∃ k' : Fin 9,
        pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 = f k' := ⟨k, rfl⟩
    simp only [hex, ↓reduceDIte]
    have hk : hex.choose = k := pairSelBits_threeNucleonTerms_injective hex.choose_spec.symm
    rw [hk]
  let e9 : Fin 9 ≃ Fin 3 × Fin 3 :=
    { toFun := threeNucleonTerms
      invFun := fun (l₁, l₂) ↦ ⟨3 * l₁.1 + l₂.1, by omega⟩
      left_inv := fun k ↦ by fin_cases k <;> rfl
      right_inv := fun ⟨l₁, l₂⟩ ↦ by fin_cases l₁ <;> fin_cases l₂ <;> rfl }
  rw [hsub, threeNucleonHamiltonian_apply, Finset.mul_sum]
  have he9 : (∑ k : Fin 9,
      if fermionPairCond (threeNucleonTerms k).1 (threeNucleonTerms k).2 j ∧
          i = pairSwapState (threeNucleonTerms k).1 (threeNucleonTerms k).2 j then
        (1 / 4 : ℂ) else 0) =
      ∑ p : Fin 3 × Fin 3,
        if fermionPairCond p.1 p.2 j ∧ i = pairSwapState p.1 p.2 j then
          (1 / 4 : ℂ) else 0 :=
    e9.sum_comp (fun p : Fin 3 × Fin 3 ↦
      if fermionPairCond p.1 p.2 j ∧ i = pairSwapState p.1 p.2 j then (1 / 4 : ℂ) else 0)
  rw [he9, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l₂ _ ↦ ?_
  split_ifs <;> ring

private lemma pairOffGate2_mem_unitaryGroup (l₁ l₂ : Fin 3) :
    pairOffGate2 l₁ l₂ ∈ Matrix.unitaryGroup (OCReg 4 6) ℂ :=
  kronecker_mem_unitary (OneMemClass.one_mem _)
    (controlledGate_mem_unitaryGroup (fun a : Bool ↦ a = true)
      (kronecker_mem_unitary (OneMemClass.one_mem _) (twoQubitPairSwap_mem_unitaryGroup l₁ l₂)))

private lemma pairUBlock6_mem_unitaryGroup (l₁ l₂ : Fin 3) :
    pairUBlock6 l₁ l₂ ∈ Matrix.unitaryGroup (OCReg 4 6) ℂ := by
  unfold pairUBlock6
  split_ifs
  · exact threeNucPerm_mem_unitaryGroup _
  · exact mul_mem (mul_mem (mul_mem (uOffGate4_mem_unitaryGroup 4 6 _)
      (uOffGate3_mem_unitaryGroup 4 6)) (pairOffGate2_mem_unitaryGroup l₁ l₂))
      (threeNucPerm_mem_unitaryGroup _)

private lemma threeNucleonOC6_mem_unitaryGroup :
    threeNucleonOC6 ∈ Matrix.unitaryGroup (OCReg 4 6) ℂ := by
  refine mul_mem (Submonoid.list_prod_mem _ fun x hx ↦ ?_) (pauliXVal_mem_unitaryGroup 4 6)
  rw [List.mem_reverse, List.mem_ofFn] at hx
  rcases hx with ⟨k, rfl⟩
  exact pairUBlock6_mem_unitaryGroup _ _

/-- Exact `(16, 5)`-block-encoding theorem: `threeNucleonCircuit5` is a 5-ancilla-qubit exact
block-encoding of `threeNucleonHamiltonian` with scale factor $\alpha = 16$ on the entire
64-dimensional six-spin-orbital Fock space. -/
theorem threeNucleonCircuit5_isExactQubitBlockEncoding :
    IsExactQubitBlockEncoding 5 6 16 threeNucleonCircuit5 threeNucleonHamiltonian := by
  have hD : diffusionOC5 ∈ Matrix.unitaryGroup OCReg5 ℂ :=
    kronecker_mem_unitary (OneMemClass.one_mem _)
      (kronecker_mem_unitary (diffusionOp_mem_unitaryGroup 4) (OneMemClass.one_mem _))
  have hOC : threeNucleonOC5 ∈ Matrix.unitaryGroup OCReg5 ℂ := by
    refine mul_mem (Submonoid.list_prod_mem _ fun x hx ↦ ?_)
      (kronecker_mem_unitary pauliXBool_mem_unitaryGroup (OneMemClass.one_mem _))
    rw [List.mem_reverse, List.mem_ofFn] at hx
    rcases hx with ⟨_, rfl⟩
    exact threeNucPerm_mem_unitaryGroup _
  have hU : threeNucleonCircuit5 ∈ Matrix.unitaryGroup ((Fin 5 → Bool) × (Fin 6 → Bool)) ℂ :=
    (reindex_mem_unitaryGroup_iff _ (diffusionOC5 * threeNucleonOC5 * diffusionOC5)).mpr
      (mul_mem (mul_mem hD hOC) hD)
  rw [isExactQubitBlockEncoding_iff, ← isExactBlockEncoding_iff]
  refine isExactBlockEncoding_of_entry_eq (by norm_num) hU fun i j ↦ ?_
  have hre : threeNucleonCircuit5 (fun _ ↦ false, i) (fun _ ↦ false, j) =
      (diffusionOC5 *ᵥ (threeNucleonOC5 *ᵥ
        (diffusionOC5 *ᵥ Pi.single (false, (fun _ ↦ false, j)) 1)))
        (false, (fun _ ↦ false, i)) := by
    let e5 := (Equiv.prodAssoc Bool (Fin 4 → Bool) (Fin 6 → Bool)).symm.trans
      (ancilla5Equiv.prodCongr (Equiv.refl (Fin 6 → Bool)))
    have he5 : ∀ x : Fin 6 → Bool,
        e5.symm (fun _ : Fin 5 ↦ false, x) = (false, (fun _ : Fin 4 ↦ false, x)) :=
      fun _ ↦ rfl
    rw [threeNucleonCircuit5, Matrix.reindex_apply, Matrix.submatrix_apply, he5 i, he5 j,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hre, diffusionOC5_mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Matrix.mulVec_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ ℓ : Fin 4 → Bool,
      (diffusionOC5 *ᵥ (threeNucleonOC5 *ᵥ Pi.single (false, (ℓ, j)) 1))
        (false, (fun _ ↦ false, i)) =
      if h : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 then
        if fermionPairCond (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j ∧
            i = pairSwapState (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j then
          (1 / 4 : ℂ) else 0
      else 0 := fun ℓ ↦ by
    rw [threeNucleonOC5_mulVec_single]
    by_cases hex : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
    · simp only [hex, ↓reduceDIte]
      by_cases hc : fermionPairCond (threeNucleonTerms hex.choose).1
          (threeNucleonTerms hex.choose).2 j
      · simp only [hc, ↓reduceIte, Matrix.mulVec_single_one, Matrix.col_apply, diffusionOC5,
          Matrix.kronecker_apply, Matrix.one_apply, diffusionOp4_zero_left, true_and, one_mul,
          mul_ite, mul_one, mul_zero]
      · simp only [hc, ↓reduceIte, Matrix.mulVec_single_one, Matrix.col_apply, diffusionOC5,
          Matrix.kronecker_apply, Matrix.one_apply, Bool.false_eq_true, zero_mul, false_and]
    · simp only [hex, ↓reduceDIte, ↓reduceIte, Matrix.mulVec_single_one, Matrix.col_apply,
        diffusionOC5, Matrix.kronecker_apply, Matrix.one_apply, Bool.false_eq_true, zero_mul]
  simp_rw [hterm]
  rw [sum_sel_eq_hamiltonian_entry]
  push_cast; ring

/-- Exact `(16, 6)` gate-level block-encoding theorem: `threeNucleonCircuit6` is a 6-ancilla-qubit
exact block-encoding of `threeNucleonHamiltonian` with scale factor $\alpha = 16$ on the entire
64-dimensional six-spin-orbital Fock space. -/
theorem threeNucleonCircuit6_isExactQubitBlockEncoding :
    IsExactQubitBlockEncoding 6 6 16 threeNucleonCircuit6 threeNucleonHamiltonian := by
  have hD : diffusionOC6 ∈ Matrix.unitaryGroup (OCReg 4 6) ℂ :=
    kronecker_mem_unitary (OneMemClass.one_mem _)
      (kronecker_mem_unitary (OneMemClass.one_mem _)
        (kronecker_mem_unitary (diffusionOp_mem_unitaryGroup 4) (OneMemClass.one_mem _)))
  have hU : threeNucleonCircuit6 ∈ Matrix.unitaryGroup ((Fin 6 → Bool) × (Fin 6 → Bool)) ℂ :=
    (reindex_mem_unitaryGroup_iff ocReg6Equiv
      (diffusionOC6 * threeNucleonOC6 * diffusionOC6)).mpr
      (mul_mem (mul_mem hD threeNucleonOC6_mem_unitaryGroup) hD)
  rw [isExactQubitBlockEncoding_iff, ← isExactBlockEncoding_iff]
  refine isExactBlockEncoding_of_entry_eq (by norm_num) hU fun i j ↦ ?_
  have hre : threeNucleonCircuit6 (fun _ ↦ false, i) (fun _ ↦ false, j) =
      (diffusionOC6 *ᵥ (threeNucleonOC6 *ᵥ
        (diffusionOC6 *ᵥ Pi.single (false, false, fun _ : Fin 4 ↦ false, j) 1)))
        (false, false, fun _ : Fin 4 ↦ false, i) := by
    have he6 : ∀ x : Fin 6 → Bool,
        ocReg6Equiv.symm (fun _ : Fin 6 ↦ false, x) = (false, false, fun _ : Fin 4 ↦ false, x) :=
      fun _ ↦ rfl
    rw [threeNucleonCircuit6, Matrix.reindex_apply, Matrix.submatrix_apply, he6 i, he6 j,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hre, diffusionOC6_mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Matrix.mulVec_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hterm : ∀ ℓ : Fin 4 → Bool,
      (diffusionOC6 *ᵥ (threeNucleonOC6 *ᵥ Pi.single (false, false, ℓ, j) 1))
        (false, false, fun _ ↦ false, i) =
      if h : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2 then
        if fermionPairCond (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j ∧
            i = pairSwapState (threeNucleonTerms h.choose).1 (threeNucleonTerms h.choose).2 j then
          (1 / 4 : ℂ) else 0
      else 0 := fun ℓ ↦ by
    rw [threeNucleonOC6_mulVec_single]
    by_cases hex : ∃ k : Fin 9, ℓ = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
    · simp only [hex, ↓reduceDIte]
      by_cases hc : fermionPairCond (threeNucleonTerms hex.choose).1
          (threeNucleonTerms hex.choose).2 j
      · simp only [hc, ↓reduceIte, Matrix.mulVec_single_one, Matrix.col_apply, diffusionOC6,
          Matrix.kronecker_apply, Matrix.one_apply, diffusionOp4_zero_left, true_and, one_mul,
          mul_ite, mul_one, mul_zero]
      · simp only [hc, ↓reduceIte, Matrix.mulVec_single_one, Matrix.col_apply, diffusionOC6,
          Matrix.kronecker_apply, Matrix.one_apply, Bool.false_eq_true, zero_mul, false_and]
    · simp only [hex, ↓reduceDIte, ↓reduceIte, Matrix.mulVec_single_one, Matrix.col_apply,
        diffusionOC6, Matrix.kronecker_apply, Matrix.one_apply, Bool.false_eq_true, zero_mul]
  simp_rw [hterm]
  rw [sum_sel_eq_hamiltonian_entry]
  push_cast; ring

private lemma circuit5_entry_eq (i j : Fin 6 → Bool) :
    (16 : ℂ) * threeNucleonCircuit5 (fun _ ↦ false, i) (fun _ ↦ false, j) =
      threeNucleonHamiltonian i j := by
  have h := (isExactBlockEncoding_iff (fun _ : Fin 5 ↦ false) 16 threeNucleonCircuit5
    threeNucleonHamiltonian).mpr ((isExactQubitBlockEncoding_iff 5 6 16 threeNucleonCircuit5
      threeNucleonHamiltonian).mp threeNucleonCircuit5_isExactQubitBlockEncoding)
  simpa using h.entry_eq i j

private lemma circuit6_entry_eq (i j : Fin 6 → Bool) :
    (16 : ℂ) * threeNucleonCircuit6 (fun _ ↦ false, i) (fun _ ↦ false, j) =
      threeNucleonHamiltonian i j := by
  have h := (isExactBlockEncoding_iff (fun _ : Fin 6 ↦ false) 16 threeNucleonCircuit6
    threeNucleonHamiltonian).mpr ((isExactQubitBlockEncoding_iff 6 6 16 threeNucleonCircuit6
      threeNucleonHamiltonian).mp threeNucleonCircuit6_isExactQubitBlockEncoding)
  simpa using h.entry_eq i j

/-- Every entry of the $9 \times 9$ $M_J = +1/2$ matrix `eq28TargetMatrix` is recovered by scaling
the ancilla-zero block of `threeNucleonCircuit5` and `threeNucleonCircuit6` by `16`. -/
theorem threeNucleonCircuit_mjPlusHalf_entry_eq (r c : Fin 9) :
    (16 : ℂ) * threeNucleonCircuit5 (fun _ ↦ false, mjPlusHalfStates r)
        (fun _ ↦ false, mjPlusHalfStates c) = eq28TargetMatrix r c ∧
      (16 : ℂ) * threeNucleonCircuit6 (fun _ ↦ false, mjPlusHalfStates r)
        (fun _ ↦ false, mjPlusHalfStates c) = eq28TargetMatrix r c := by
  rw [circuit5_entry_eq, circuit6_entry_eq, ← mjPlusHalfBlockMatrix_eq_eq28TargetMatrix,
    mjPlusHalfBlockMatrix_apply]
  exact ⟨rfl, rfl⟩

private lemma mjPlusHalfZero_col_nat (φ : Fin 6 → Bool) :
    (∑ l₁ : Fin 3, ∑ l₂ : Fin 3,
      if fermionPairCond l₁ l₂ (mjPlusHalfStates 0) ∧
          φ = pairSwapState l₁ l₂ (mjPlusHalfStates 0) then (1 : ℕ) else 0) =
      if φ = mjPlusHalfStates 0 ∨ φ = mjPlusHalfStates 8 then 1 else 0 := by
  revert φ; decide

/-- Explicit column evaluation on input $|110100\rangle = \mathrm{mjPlusHalfStates}\ 0$: the
ancilla-zero matrix element `(φ, mjPlusHalfStates 0)` of `threeNucleonCircuit5` equals `1 / 16`
for `φ = mjPlusHalfStates 0` (`|110100⟩`) and `φ = mjPlusHalfStates 8` (`|000111⟩`), and `0` for
all other 62 states `φ : Fin 6 → Bool`. -/
theorem threeNucleonCircuit5_entry_mjPlusHalfZero (φ : Fin 6 → Bool) :
    threeNucleonCircuit5 (fun _ ↦ false, φ) (fun _ ↦ false, mjPlusHalfStates 0) =
      if φ = mjPlusHalfStates 0 ∨ φ = mjPlusHalfStates 8 then (1 / 16 : ℂ) else 0 := by
  have hentry := circuit5_entry_eq φ (mjPlusHalfStates 0)
  have hcol : threeNucleonHamiltonian φ (mjPlusHalfStates 0) =
      if φ = mjPlusHalfStates 0 ∨ φ = mjPlusHalfStates 8 then (1 : ℂ) else 0 := by
    rw [threeNucleonHamiltonian_apply]
    have hcast := congrArg (Nat.cast (R := ℂ)) (mjPlusHalfZero_col_nat φ)
    push_cast at hcast
    exact hcast
  rw [hcol] at hentry
  apply mul_left_cancel₀ (by norm_num : (16 : ℂ) ≠ 0)
  rw [hentry]
  split_ifs <;> ring

/-- Sharp iff-characterization of the post-selected amplitudes on input `mjPlusHalfStates 0`:
the ancilla-zero entry equals `1 / 16` iff `φ ∈ {mjPlusHalfStates 0, mjPlusHalfStates 8}` and
equals `0` on the remaining 62 basis states. -/
theorem threeNucleonCircuit5_entry_mjPlusHalfZero_iff (φ : Fin 6 → Bool) :
    (threeNucleonCircuit5 (fun _ ↦ false, φ) (fun _ ↦ false, mjPlusHalfStates 0) = (1 / 16 : ℂ) ↔
        φ = mjPlusHalfStates 0 ∨ φ = mjPlusHalfStates 8) ∧
      (threeNucleonCircuit5 (fun _ ↦ false, φ) (fun _ ↦ false, mjPlusHalfStates 0) = 0 ↔
        φ ≠ mjPlusHalfStates 0 ∧ φ ≠ mjPlusHalfStates 8) := by
  rw [threeNucleonCircuit5_entry_mjPlusHalfZero]
  split_ifs with h
  · refine ⟨⟨fun _ ↦ h, fun _ ↦ rfl⟩, ⟨fun h0 ↦ by norm_num at h0, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
    exact absurd h (not_or.mpr ⟨h1, h2⟩)
  · have hnot : φ ≠ mjPlusHalfStates 0 ∧ φ ≠ mjPlusHalfStates 8 := not_or.mp h
    exact ⟨⟨fun h0 ↦ by norm_num at h0, fun h' ↦ absurd h' h⟩, ⟨fun _ ↦ hnot, fun _ ↦ rfl⟩⟩

/-- Canonical 5-to-6 ancilla embedding inserting `a = false` at qubit index `1`, mapping
`(v, ℓ)` onto `(v, false, ℓ)` so the 6-ancilla Figure 14 circuit `threeNucleonCircuit6` agrees
exactly with `threeNucleonCircuit5` on the `a = 0` subspace. -/
def ancilla5To6 (b : Fin 5 → Bool) : Fin 6 → Bool :=
  fun i ↦ if i.1 = 0 then b 0 else if i.1 = 1 then false else b ⟨i.1 - 1, by omega⟩

lemma ancilla5To6_apply_zero : ancilla5To6 (fun _ ↦ false) = fun _ ↦ false := by
  ext i; simp only [ancilla5To6]; split_ifs <;> rfl

private lemma ocReg6Equiv_symm_ancilla5To6 (b : Fin 5 → Bool) (x : Fin 6 → Bool) :
    ocReg6Equiv.symm (ancilla5To6 b, x) =
      ((ancilla5Equiv.symm b).1, false, (ancilla5Equiv.symm b).2, x) := by
  ext <;> simp [ocReg6Equiv, ancilla6Equiv, ancilla5Equiv, ancilla5To6]

/-- Exact 6-ancilla / 5-ancilla circuit correspondence (`examples.tex:255-292`): on input ancillas
`0^6`, the explicit 4-slice gate-level Figure 14 circuit `threeNucleonCircuit6` has the exact same
output amplitudes on `(ancilla5To6 b, i)` as `threeNucleonCircuit5` on `(b, i)`. -/
theorem threeNucleonCircuit6_zero_anc_eq_five (b : Fin 5 → Bool) (i j : Fin 6 → Bool) :
    threeNucleonCircuit6 (ancilla5To6 b, i) (fun _ ↦ false, j) =
      threeNucleonCircuit5 (b, i) (fun _ ↦ false, j) := by
  set v : Bool := (ancilla5Equiv.symm b).1
  set ℓ : Fin 4 → Bool := (ancilla5Equiv.symm b).2
  have hre6 : threeNucleonCircuit6 (ancilla5To6 b, i) (fun _ ↦ false, j) =
      (diffusionOC6 *ᵥ (threeNucleonOC6 *ᵥ
        (diffusionOC6 *ᵥ Pi.single (false, false, fun _ : Fin 4 ↦ false, j) 1)))
        (v, false, ℓ, i) := by
    have he6j : ocReg6Equiv.symm (fun _ : Fin 6 ↦ false, j) =
        (false, false, fun _ : Fin 4 ↦ false, j) := rfl
    rw [threeNucleonCircuit6, Matrix.reindex_apply, Matrix.submatrix_apply,
      ocReg6Equiv_symm_ancilla5To6 b i, he6j, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_single_one, Matrix.col_apply]
  have hre5 : threeNucleonCircuit5 (b, i) (fun _ ↦ false, j) =
      (diffusionOC5 *ᵥ (threeNucleonOC5 *ᵥ
        (diffusionOC5 *ᵥ Pi.single (false, (fun _ : Fin 4 ↦ false, j)) 1)))
        (v, (ℓ, i)) := by
    let e5 := (Equiv.prodAssoc Bool (Fin 4 → Bool) (Fin 6 → Bool)).symm.trans
      (ancilla5Equiv.prodCongr (Equiv.refl (Fin 6 → Bool)))
    have he5b : e5.symm (b, i) = (v, (ℓ, i)) := rfl
    have he5j : e5.symm (fun _ : Fin 5 ↦ false, j) = (false, (fun _ : Fin 4 ↦ false, j)) := rfl
    rw [threeNucleonCircuit5, Matrix.reindex_apply, Matrix.submatrix_apply, he5b, he5j,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hre6, hre5, diffusionOC6_mulVec_zero, diffusionOC5_mulVec_zero, Matrix.mulVec_smul,
    Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Matrix.mulVec_sum, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  rw [threeNucleonOC6_mulVec_single, threeNucleonOC5_mulVec_single]
  by_cases hex : ∃ k : Fin 9, ℓ' = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
  · simp only [hex, ↓reduceDIte]
    by_cases hc : fermionPairCond (threeNucleonTerms hex.choose).1
        (threeNucleonTerms hex.choose).2 j
    · simp [hc, Matrix.col_apply, diffusionOC6, diffusionOC5, Matrix.one_apply]
    · simp [hc, Matrix.col_apply, diffusionOC6, diffusionOC5, Matrix.one_apply]
  · simp [hex, Matrix.col_apply, diffusionOC6, diffusionOC5, Matrix.one_apply]

/-- On input ancillas `0^6`, `threeNucleonCircuit6` produces `0` amplitude on every branch whose
controlling ancilla bit `b 1` is `true` (showing no weight escapes outside the `ancilla5To6`
subspace). -/
theorem threeNucleonCircuit6_anc_one_eq_zero {b : Fin 6 → Bool} (hb : b 1 = true)
    (i j : Fin 6 → Bool) :
    threeNucleonCircuit6 (b, i) (fun _ ↦ false, j) = 0 := by
  have hre6 : threeNucleonCircuit6 (b, i) (fun _ ↦ false, j) =
      (diffusionOC6 *ᵥ (threeNucleonOC6 *ᵥ
        (diffusionOC6 *ᵥ Pi.single (false, false, fun _ : Fin 4 ↦ false, j) 1)))
        (b 0, true, fun r ↦ b ⟨r.1 + 2, by omega⟩, i) := by
    have he6b : ocReg6Equiv.symm (b, i) = (b 0, true, fun r ↦ b ⟨r.1 + 2, by omega⟩, i) := by
      simp [ocReg6Equiv, ancilla6Equiv, hb]
    have he6j : ocReg6Equiv.symm (fun _ : Fin 6 ↦ false, j) =
        (false, false, fun _ : Fin 4 ↦ false, j) := rfl
    rw [threeNucleonCircuit6, Matrix.reindex_apply, Matrix.submatrix_apply, he6b, he6j,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.col_apply]
  rw [hre6, diffusionOC6_mulVec_zero, Matrix.mulVec_smul, Matrix.mulVec_sum, Matrix.mulVec_smul,
    Matrix.mulVec_sum]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h0 : (∑ x : Fin 4 → Bool, (diffusionOC6 *ᵥ
      (threeNucleonOC6 *ᵥ Pi.single (false, false, x, j) 1))
      (b 0, true, fun r ↦ b ⟨r.1 + 2, by omega⟩, i)) = 0 := by
    refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
    rw [threeNucleonOC6_mulVec_single]
    by_cases hex : ∃ k : Fin 9, ℓ' = pairSelBits (threeNucleonTerms k).1 (threeNucleonTerms k).2
    · simp only [hex, ↓reduceDIte]
      by_cases hc : fermionPairCond (threeNucleonTerms hex.choose).1
          (threeNucleonTerms hex.choose).2 j
      · simp [hc, diffusionOC6, Matrix.col_apply, Matrix.one_apply]
      · simp [hc, diffusionOC6, Matrix.col_apply, Matrix.one_apply]
    · simp [hex, diffusionOC6, Matrix.col_apply, Matrix.one_apply]
  rw [h0, mul_zero]

/-- Explicit 6-ancilla Figure 14 column evaluation on input `|110100⟩ = mjPlusHalfStates 0`:
equals `1 / 16` for `φ ∈ {mjPlusHalfStates 0, mjPlusHalfStates 8}` and `0` otherwise. -/
theorem threeNucleonCircuit6_entry_mjPlusHalfZero (φ : Fin 6 → Bool) :
    threeNucleonCircuit6 (fun _ ↦ false, φ) (fun _ ↦ false, mjPlusHalfStates 0) =
      if φ = mjPlusHalfStates 0 ∨ φ = mjPlusHalfStates 8 then (1 / 16 : ℂ) else 0 := by
  nth_rw 1 [← ancilla5To6_apply_zero]
  rw [threeNucleonCircuit6_zero_anc_eq_five, threeNucleonCircuit5_entry_mjPlusHalfZero]

/-- Sharp iff-characterization of the 6-ancilla Figure 14 post-selected amplitudes on input
`mjPlusHalfStates 0`. -/
theorem threeNucleonCircuit6_entry_mjPlusHalfZero_iff (φ : Fin 6 → Bool) :
    (threeNucleonCircuit6 (fun _ ↦ false, φ) (fun _ ↦ false, mjPlusHalfStates 0) = (1 / 16 : ℂ) ↔
        φ = mjPlusHalfStates 0 ∨ φ = mjPlusHalfStates 8) ∧
      (threeNucleonCircuit6 (fun _ ↦ false, φ) (fun _ ↦ false, mjPlusHalfStates 0) = 0 ↔
        φ ≠ mjPlusHalfStates 0 ∧ φ ≠ mjPlusHalfStates 8) := by
  rw [threeNucleonCircuit6_entry_mjPlusHalfZero]
  split_ifs with h
  · refine ⟨⟨fun _ ↦ h, fun _ ↦ rfl⟩, ⟨fun h0 ↦ by norm_num at h0, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
    exact absurd h (not_or.mpr ⟨h1, h2⟩)
  · have hnot : φ ≠ mjPlusHalfStates 0 ∧ φ ≠ mjPlusHalfStates 8 := not_or.mp h
    exact ⟨⟨fun h0 ↦ by norm_num at h0, fun h' ↦ absurd h' h⟩, ⟨fun _ ↦ hnot, fun _ ↦ rfl⟩⟩

end Papers.arxiv_2402_11205
